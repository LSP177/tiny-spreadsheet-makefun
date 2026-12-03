import{mkdirSync as mk,readdirSync as rd,readFileSync as rf,writeFileSync as wf}from'node:fs';
import{join as J}from'node:path';
let{MAKEFUN_INPUT_DIR:I='/input',MAKEFUN_OUTPUT_DIR:O='/output'}=process.env,
[D,V,RF,NM,A,U,CI]='#DIV/0! #VALUE! #REF! #NAME? #N/A #NUM! #CIRC!'.split(' ').map(s=>({e:s}));
let er=v=>!!v?.e,fn=x=>isFinite(x)?x:U,fl=Math.floor,M=Math,isN=v=>typeof v=='number',isS=v=>typeof v=='string',isB=v=>typeof v=='boolean',
TK=/\s*(?:(\d+(?:\.\d+)?)|("(?:[^"]|"")*")|(\$?[A-Z]\$?[1-9]\d{0,2}(?::\$?[A-Z]\$?[1-9]\d{0,2})?)(?![A-Za-z0-9_.(])|([A-Za-z_][A-Za-z0-9_.]*)|(<>|<=|>=|[-+*/^&=<>%(),]))/y,
co=s=>[s.charCodeAt(0)-64,+s.slice(1)];
let parse=s=>{let ts=[],m;TK.lastIndex=0;
while(m=TK.exec(s))ts.push(m);
let i=0,op=v=>ts[i]?.[5]===v;
let bin=(nx,os)=>()=>{let a=nx();while(ts[i]&&os.includes(ts[i][5]))a=['b',ts[i++][5],a,nx()];return a};
let prim=()=>{let t=ts[i++];
if(t[1])return['l',+t[1]];
if(t[2])return['l',t[2].slice(1,-1).replaceAll('""','"')];
if(t[3]){let[a,b]=t[3].replaceAll('$','').split(':').map(co);
return b?['g',M.min(a[0],b[0]),M.min(a[1],b[1]),M.max(a[0],b[0]),M.max(a[1],b[1])]:['r',a[0],a[1]]}
if(t[4]){let w=t[4].toUpperCase();
if(op('(')){i++;let a=[];if(!op(')')){a.push(cmp());while(op(',')){i++;a.push(cmp())}}i++;return['f',w,a]}
return w=='TRUE'||w=='FALSE'?['l',w=='TRUE']:['w']}
let e=cmp();i++;return e};
let un=()=>op('-')||op('+')?['n',ts[i++][5],un()]:prim();
let pct=()=>{let a=un();while(op('%')){i++;a=['p',a]}return a};
let cmp=bin(bin(bin(bin(bin(pct,'^'),'*/'),'+-'),'&'),'=<><=>=');
return cmp()};
let dys=(y,m,d)=>{y-=m<=2?1:0;let e=fl(y/400),o=y-e*400;
return e*146097+o*365+fl(o/4)-fl(o/100)+fl((153*(m+(m>2?-3:9))+2)/5)+d-1-719468},
civ=z=>{z+=719468;let e=fl(z/146097),d=z-e*146097,y=fl((d-fl(d/1460)+fl(d/36524)-fl(d/146096))/365),
w=d-(365*y+fl(y/4)-fl(y/100)),p=fl((5*w+2)/153),m=p+(p<10?3:-9);
return[y+e*400+(m<=2?1:0),m,w-fl((153*p+2)/5)+1]},
EP=dys(1899,12,30),
col=(n,s,q)=>{let t=n[0];if(t=='r')s.push(n);else if(t=='g')q.push(n);
else if(t=='b'){col(n[2],s,q);col(n[3],s,q)}else if(t=='n')col(n[2],s,q);
else if(t=='p')col(n[1],s,q);else if(t=='f')for(let a of n[2])col(a,s,q)};
let book=t=>{let C=new Map(),fs=[];
for(let ln of t.split('\n')){if(!ln)continue;
let p=ln.indexOf('\t'),rf=ln.slice(0,p),s=ln.slice(p+1),[c,r]=co(rf),x={c,r,rf};
if(s[0]=='='){x.ast=parse(s.slice(1));fs.push(x)}
else x.v=s[0]=="'"?s.slice(1):s=='TRUE'?true:s=='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s;
C.set(r*32+c,x)}
for(let f of fs){let s=[],q=[],o=new Set();col(f.ast,s,q);
for(let g of s){let y=C.get(g[2]*32+g[1]);if(y?.ast)o.add(y)}
for(let g of q)for(let y of fs)if(y.c>=g[1]&&y.c<=g[3]&&y.r>=g[2]&&y.r<=g[4])o.add(y);
f.dep=[...o]}
for(let f of fs){let sn=new Set(),st=[...f.dep];
while(st.length){let x=st.pop();if(x===f){f.circ=1;break}if(sn.has(x))continue;sn.add(x);for(let y of x.dep)st.push(y)}}
let get=(c,r)=>{let x=C.get(r*32+c);
if(!x)return null;if(!x.ast)return x.v;if(x.circ)return CI;
if(x.v===undefined){let v=ev(x.ast);x.v=v===null?0:v===undefined?V:v}return x.v},
NR=/^\s*([+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?)\s*(%?)\s*$/,
toN=v=>{if(isN(v))return v;if(v===null)return 0;if(er(v))return v;if(isB(v))return v?1:0;
let m=NR.exec(v);return m===null?V:m[2]?+m[1]/100:+m[1]},
toT=v=>{if(isS(v))return v;if(v===null)return'';if(er(v))return v;if(isB(v))return v?'TRUE':'FALSE';
return v===0?'0':+v.toPrecision(15)+''},
toB=v=>{if(isB(v))return v;if(er(v))return v;if(v===null)return false;if(isN(v))return v!==0;
let u=v.toUpperCase();return u=='TRUE'?true:u=='FALSE'?false:V},
rk=v=>isN(v)?0:isS(v)?1:2,
ord2=(a,b)=>{if(a===null||b===null){if(a===null&&b===null)return 0;
if(a===null)a=isN(b)?0:isS(b)?'':false;else b=isN(a)?0:isS(a)?'':false}
let x=rk(a),y=rk(b);if(x!==y)return x<y?-1:1;
if(x===1){a=a.toLowerCase();b=b.toLowerCase()}
return a<b?-1:a>b?1:0},
rc=n=>n[0]=='g'?n.slice(1):n[0]=='r'?[n[1],n[2],n[1],n[2]]:null,
cs=q=>{let o=[];for(let r=q[1];r<=q[3];r++)for(let c=q[0];c<=q[2];c++)o.push(get(c,r));return o},
nums=g=>{let o=[];for(let a of g){let q=rc(a);
if(q)for(let v of cs(q)){if(er(v))return v;if(isN(v))o.push(v)}
else{let v=toN(ev(a));if(er(v))return v;o.push(v)}}return o},
lk=(v,l,t)=>{let f=-1;for(let k=0;k<l.length;k++){let x=l[k];
if(x===null||er(x)||rk(x)!==rk(v))continue;let o=ord2(x,v);
if(t===0){if(o===0)return k}else if(t===1?o<=0:o>=0)f=k;else break}return f},
wn=a=>{let v=toN(ev(a));return er(v)?v:M.trunc(v)},
ct=(a,l,h)=>a.length>=l&&a.length<=h,
ext=(a,hi)=>{let xs=nums(a);if(er(xs))return xs;let m=xs[0]??0;for(let x of xs)if(hi?x>m:x<m)m=x;return m},
sd=(a,l)=>{if(!ct(a,1,2))return V;let t=toT(ev(a[0]));if(er(t))return t;
let n=a.length==2?wn(a[1]):1;if(er(n))return n;if(n<0)return V;
return l?t.slice(0,n):n===0?'':t.slice(-n)},
part=(a,k)=>{if(!ct(a,1,1))return V;let n=toN(ev(a[0]));if(er(n))return n;n=fl(n);
return n<61||n>2958465?U:civ(n+EP)[k]},
F={
SUM:a=>{let xs=nums(a);return er(xs)?xs:fn(xs.reduce((p,q)=>p+q,0))},
AVERAGE:a=>{let xs=nums(a);return er(xs)?xs:xs.length===0?D:fn(xs.reduce((p,q)=>p+q,0)/xs.length)},
MIN:a=>ext(a,0),MAX:a=>ext(a,1),
COUNT:a=>{let n=0;for(let x of a){let q=rc(x);
if(q){for(let v of cs(q))if(isN(v))n++}
else{let v=ev(x);if(isN(v))n++;else if(isB(v)||(isS(v)&&!er(toN(v))))n++}}return n},
IF:a=>{if(!ct(a,2,3))return V;let c=toB(ev(a[0]));return er(c)?c:c?ev(a[1]):a.length==3?ev(a[2]):false},
VLOOKUP:a=>{if(!ct(a,3,4))return V;let v=ev(a[0]);if(er(v))return v;if(v===null)return A;
let q=rc(a[1]);if(!q)return V;let cl=wn(a[2]);if(er(cl))return cl;
let ap=a.length==4?toB(ev(a[3])):true;if(er(ap))return ap;
if(cl<1)return V;if(cl>q[2]-q[0]+1)return RF;
let k=lk(v,cs([q[0],q[1],q[0],q[3]]),ap?1:0);return k<0?A:get(q[0]+cl-1,q[1]+k)},
INDEX:a=>{if(!ct(a,2,3))return V;let q=rc(a[0]);if(!q)return V;
let rw=wn(a[1]);if(er(rw))return rw;let cl=1;
if(a.length==3){cl=wn(a[2]);if(er(cl))return cl}
else if(q[1]===q[3]&&q[2]>q[0]){cl=rw;rw=1}
if(rw<1||cl<1)return V;if(rw>q[3]-q[1]+1||cl>q[2]-q[0]+1)return RF;
return get(q[0]+cl-1,q[1]+rw-1)},
MATCH:a=>{if(!ct(a,2,3))return V;let v=ev(a[0]);if(er(v))return v;if(v===null)return A;
let q=rc(a[1]);if(!q)return V;let t=1;
if(a.length==3){t=wn(a[2]);if(er(t))return t;t=M.sign(t)}
if(q[1]!==q[3]&&q[0]!==q[2])return A;
let k=lk(v,cs(q),t);return k<0?A:k+1},
CONCAT:a=>{let s='';for(let x of a){let q=rc(x);
for(let v of q?cs(q):[ev(x)]){let t=toT(v);if(er(t))return t;s+=t}}return s},
LEFT:a=>sd(a,1),RIGHT:a=>sd(a,0),
LEN:a=>{if(!ct(a,1,1))return V;let t=toT(ev(a[0]));return er(t)?t:t.length},
DATE:a=>{if(!ct(a,3,3))return V;let p=[];
for(let x of a){let v=wn(x);if(er(v))return v;p.push(v)}
if(p[0]<1900||p[0]>9999)return U;
let ms=p[0]*12+p[1]-1,yy=fl(ms/12),s=dys(yy,ms-yy*12+1,1)+p[2]-1-EP;
return s<61||s>2958465?U:s},
YEAR:a=>part(a,0),MONTH:a=>part(a,1),DAY:a=>part(a,2)},
ev=n=>{switch(n[0]){
case'l':return n[1];case'r':return get(n[1],n[2]);case'g':return V;case'w':return NM;
case'n':{if(n[1]=='+')return ev(n[2]);let x=toN(ev(n[2]));return er(x)?x:x===0?0:-x}
case'p':{let x=toN(ev(n[1]));return er(x)?x:x/100}
case'f':return Object.hasOwn(F,n[1])?F[n[1]](n[2]):NM;
case'b':return bin(n[1],ev(n[2]),ev(n[3]))}},
bin=(o,a,b)=>{if(o=='&'){let s=toT(a);if(er(s))return s;let t=toT(b);return er(t)?t:s+t}
if('<=>'.includes(o[0])){if(er(a))return a;if(er(b))return b;
let z=ord2(a,b);return o=='='?z===0:o=='<>'?z!==0:o=='<'?z<0:o=='>'?z>0:o=='<='?z<=0:z>=0}
let x=toN(a);if(er(x))return x;let y=toN(b);if(er(y))return y;
if(o=='+')return fn(x+y);if(o=='-')return fn(x-y);if(o=='*')return fn(x*y);
if(o=='/')return y===0?D:fn(x/y);
if(x===0&&y===0)return U;if(x===0&&y<0)return D;
let p=M.pow(x,y);return p!==p?U:fn(p)},
fmt=v=>er(v)?v.e:isB(v)?v?'TRUE':'FALSE':isS(v)?JSON.stringify(v):v===null?'0':v+'';
return fs.map(f=>`${f.rf}\t${fmt(get(f.c,f.r))}\n`).join('')};
for(let id of rd(I).sort()){mk(J(O,id),{recursive:true});
wf(J(O,id,'values.txt'),book(rf(J(I,id,'workbook.txt'),'utf8')))}
