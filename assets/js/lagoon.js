// The animated lagoon on the home page: contour chart, island, shark, fish, crabs, octopus, sonar and night mode.
{
const $=s=>document.querySelector(s),$$=s=>[...document.querySelectorAll(s)];
const TAU=Math.PI*2,clamp=(v,a,b)=>Math.max(a,Math.min(b,v)),now=()=>performance.now(),f1=v=>v.toFixed(1);
const hex=h=>[parseInt(h.slice(1,3),16),parseInt(h.slice(3,5),16),parseInt(h.slice(5,7),16)];
const mix=(a,b,k)=>{k=clamp(k,0,1);const A=hex(a),B=hex(b);return'#'+A.map((v,i)=>Math.round(v+(B[i]-v)*k).toString(16).padStart(2,'0')).join('')};
const angD=(a,b)=>Math.atan2(Math.sin(a-b),Math.cos(a-b)),lerpA=(a,b,k)=>a+angD(b,a)*k;
let seed=1;const rnd=()=>(seed=seed*16807%2147483647)/2147483647,srand=s=>{seed=s};
const docY=el=>el.getBoundingClientRect().top+scrollY;

/* ---------- the chart, drawn once as vector contours ---------- */
const C=.62,STEP=.22,LINE=.11;
const WATER=['#d9f5ec','#bdeee3','#9de4da','#80d8d2','#67cbcb','#50bac4','#40a8bc','#3497b3','#2b86a9','#24789f','#1f6c96','#1b628c'];
const NWATER=WATER.map((c,k)=>mix('#2f727a','#071828',Math.pow(k/11,.8)));
const LAND=[[0,'#ead6a1'],[.035,'#f6e6b9'],[.14,'#aedb9c'],[.26,'#84c686'],[.4,'#64b16f']];
const NLAND=['#66624f','#75715c','#41604d','#365544','#2c4a3b'];
{let s='';WATER.forEach((c,k)=>s+=`#map .w${k}{fill:${c}}body.night #map .w${k}{fill:${NWATER[k]}}`);LAND.forEach((l,k)=>s+=`#map .l${k}{fill:${l[1]}}body.night #map .l${k}{fill:${NLAND[k]}}`);const st=document.createElement('style');st.textContent=s;document.head.appendChild(st)}
const M={ok:false,key:'',isle:false},mapEl=$('#map'),canEl=$('#canopy');

function heightFn(ic,ir,isle){
 const dep=y=>1.6*(1-Math.exp(-y/1500)),A=isle?1.25+dep(ic.y):0,B=isle?1:0;
 return (X,Y)=>{
  const dx=(X-ic.x)/ir,dy=(Y-ic.y)/(ir*.86),lx=(X-ic.x-ir*.5)/(ir*.48),ly=(Y-ic.y+ir*.36)/(ir*.42),sx=(X-ic.x+ir*1.75)/(ir*.55),sy=(Y-ic.y-ir*1.1)/(ir*.34);
  return A*Math.exp(-(dx*dx+dy*dy)*1.15)+B*(.34*Math.exp(-(lx*lx+ly*ly))+.5*Math.exp(-(sx*sx+sy*sy)))
   +.15*(Math.sin(X*.011+Y*.004)+Math.sin(Y*.013-X*.006+1.7))+.1*Math.sin(X*.0043+1)*Math.sin(Y*.0035+2)+.05*Math.sin(X*.031+Y*.027)-dep(Y)-.05};
}
function sampleGrid(hf,W0,end,g){
 const nx=Math.ceil(W0/g)+6,ny=Math.ceil(end/g)+6,ox=-2*g,oy=-2*g,v=new Float32Array(nx*ny);
 for(let j=0;j<ny;j++){const Y=oy+j*g;for(let i=0;i<nx;i++)v[j*nx+i]=(j===0||j===ny-1||i===0||i===nx-1)?-1e9:hf(ox+i*g,Y)}
 const rmin=new Float32Array(ny),rmax=new Float32Array(ny);
 for(let j=0;j<ny-1;j++){let lo=1e9,hi=-1e9;for(let r=j;r<=j+1;r++)for(let i=1;i<nx-1;i++){const q=v[r*nx+i];if(q>-1e8){if(q<lo)lo=q;if(q>hi)hi=q}}rmin[j]=lo;rmax[j]=hi}
 return{v,nx,ny,ox,oy,g,rmin,rmax};
}
/* marching squares, linked into closed loops */
function iso(G,level){
 const{v,nx,ny,ox,oy,g,rmin,rmax}=G,pts=new Map(),adj=new Map();
 const add=(k,x,y)=>{if(!pts.has(k))pts.set(k,[x,y]);return k};
 const link=(a,b)=>{const A=adj.get(a);A?A.push(b):adj.set(a,[b]);const B=adj.get(b);B?B.push(a):adj.set(b,[a])};
 const cell=(i,j)=>{
  const a=v[j*nx+i],b=v[j*nx+i+1],c=v[(j+1)*nx+i+1],d=v[(j+1)*nx+i];
  const idx=(a>=level?8:0)|(b>=level?4:0)|(c>=level?2:0)|(d>=level?1:0);
  if(idx===0||idx===15)return;
  const x0=ox+i*g,y0=oy+j*g,kT=(j*nx+i)*2,kL=kT+1,kB=((j+1)*nx+i)*2,kR=(j*nx+i+1)*2+1;
  const T=()=>add(kT,x0+g*(level-a)/(b-a),y0),R=()=>add(kR,x0+g,y0+g*(level-b)/(c-b)),B=()=>add(kB,x0+g*(level-d)/(c-d),y0+g),L=()=>add(kL,x0,y0+g*(level-a)/(d-a));
  switch(idx){
   case 1:case 14:link(L(),B());break;
   case 2:case 13:link(B(),R());break;
   case 3:case 12:link(L(),R());break;
   case 4:case 11:link(T(),R());break;
   case 6:case 9:link(T(),B());break;
   case 7:case 8:link(L(),T());break;
   case 5:if((a+b+c+d)/4>=level){link(T(),L());link(R(),B())}else{link(T(),R());link(L(),B())}break;
   case 10:if((a+b+c+d)/4>=level){link(T(),R());link(L(),B())}else{link(L(),T());link(R(),B())}break;
  }
 };
 for(let j=0;j<ny-1;j++){
  if(rmax[j]<level)continue;
  if(rmin[j]>level&&j>0&&j<ny-2){cell(0,j);cell(nx-2,j);continue}
  for(let i=0;i<nx-1;i++)cell(i,j);
 }
 const loops=[],seen=new Set();
 for(const k of adj.keys()){
  if(seen.has(k))continue;const l=[];let prev=-1,cur=k;
  for(;;){seen.add(cur);l.push(pts.get(cur));const n=adj.get(cur),nx2=n[0]!==prev?n[0]:n[1];if(nx2===undefined||seen.has(nx2))break;prev=cur;cur=nx2}
  if(l.length>3)loops.push(l);
 }
 return loops;
}
function simp(l){if(l.length<6)return l;const o=[l[0]];let a=l[0];for(let i=1;i<l.length-1;i++){const b=l[i],c=l[i+1],dx=c[0]-a[0],dy=c[1]-a[1],L=Math.hypot(dx,dy)||1;if(Math.abs((b[0]-a[0])*dy-(b[1]-a[1])*dx)/L>.3){o.push(b);a=b}}o.push(l[l.length-1]);return o}
const dOf=ls=>{let d='';for(const l of ls){const s=simp(l);d+='M'+f1(s[0][0])+' '+f1(s[0][1]);for(let i=1;i<s.length;i++)d+=' '+f1(s[i][0])+' '+f1(s[i][1]);d+='Z'}return d};

/* palms go on their own layer above the water light, so nothing shimmers across the fronds */
function islandArt(hf,ic,ir){
 srand(23);const P=[],np=ir>120?5:3;
 for(let k=0;k<500&&P.length<np;k++){const a=rnd()*TAU,r=Math.sqrt(rnd())*ir*.6,x=ic.x+Math.cos(a)*r,y=ic.y+Math.sin(a)*r;if(hf(x,y)<C+.17||P.some(p=>Math.hypot(p.x-x,p.y-y)<ir*.28))continue;P.push({x,y,L:ir*(.2+rnd()*.05)})}
 const B=[];
 for(let k=0;k<500&&B.length<7;k++){const a=rnd()*TAU,r=Math.sqrt(rnd())*ir*.62,x=ic.x+Math.cos(a)*r,y=ic.y+Math.sin(a)*r;if(hf(x,y)<C+.12||P.some(p=>Math.hypot(p.x-x,p.y-y)<p.L*.95)||B.some(b=>Math.hypot(b.x-x,b.y-y)<ir*.13))continue;B.push({x,y,r:ir*(.028+rnd()*.016)})}
 let bs='',ps='',bush='',palm='';
 const blobs=[[0,0,1],[-.9,.3,.75],[.8,.45,.7],[.1,-.8,.65]];
 for(const b of B){for(const[ox,oy,k]of blobs)bs+=`<circle cx="${f1(b.x+ox*b.r)}" cy="${f1(b.y+oy*b.r)}" r="${f1(b.r*k)}"/>`;
  for(const[ox,oy,k]of blobs)bush+=`<circle class="b1" cx="${f1(b.x+ox*b.r)}" cy="${f1(b.y+oy*b.r)}" r="${f1(b.r*k)}"/>`;
  for(const[ox,oy,k]of blobs)bush+=`<circle class="b2" cx="${f1(b.x+ox*b.r-b.r*k*.25)}" cy="${f1(b.y+oy*b.r-b.r*k*.3)}" r="${f1(b.r*k*.55)}"/>`}
 for(const p of P){
  const rot=rnd()*TAU,nf=9;
  for(let i=0;i<nf;i++){
   const a=rot+i/nf*TAU+(rnd()-.5)*.3,len=p.L*(.8+rnd()*.35),bend=(rnd()-.5)*.8,x0=p.x,y0=p.y,x2=x0+Math.cos(a)*len,y2=y0+Math.sin(a)*len,x1=x0+Math.cos(a+bend*.35)*len*.55,y1=y0+Math.sin(a+bend*.35)*len*.55,wm=len*.17,Lp=[],Rp=[];
   for(let j=0;j<=12;j++){const s=.08+.92*j/12,u=1-s,bx=u*u*x0+2*u*s*x1+s*s*x2,by=u*u*y0+2*u*s*y1+s*s*y2,tx=2*u*(x1-x0)+2*s*(x2-x1),ty=2*u*(y1-y0)+2*s*(y2-y1),tl=Math.hypot(tx,ty)||1,w=wm*Math.pow(Math.sin(Math.PI*Math.min(.97,s)),.75)*(j%2?.45:1);
    Lp.push(f1(bx-ty/tl*w)+' '+f1(by+tx/tl*w));Rp.push(f1(bx+ty/tl*w)+' '+f1(by-tx/tl*w))}
   const d=`M${f1(x0)} ${f1(y0)} ${Lp.join(' ')} ${f1(x2)} ${f1(y2)} ${Rp.reverse().join(' ')}Z`,lit=Math.cos(a+Math.PI*.75);
   ps+=`<path d="${d}"/>`;
   palm+=`<path class="${lit>.35?'fl':lit<-.35?'fd':'fm'}" d="${d}"/><path class="fr" d="M${f1(x0)} ${f1(y0)}Q${f1(x1)} ${f1(y1)} ${f1(x2)} ${f1(y2)}"/>`;
  }
  for(let i=0;i<3;i++){const a=rot+i*2.1;palm+=`<circle class="cn" cx="${f1(p.x+Math.cos(a)*p.L*.1)}" cy="${f1(p.y+Math.sin(a)*p.L*.1)}" r="${f1(p.L*.075)}"/>`}
 }
 return{under:`<g class="sh" filter="url(#soft)"><g transform="translate(4 6)">${bs}</g><g transform="translate(9 13)">${ps}</g></g>${bush}`,over:palm};
}
function buildMap(force){
 const W0=document.documentElement.clientWidth,end=$('main').offsetHeight,sp=$('#spot').getBoundingClientRect(),isle=sp.width>40&&sp.height>40;
 const ic=isle?{x:Math.round(sp.left+sp.width*.5),y:Math.round(sp.top+scrollY+sp.height*.5)}:{x:-4000,y:-4000},ir=isle?Math.round(clamp(Math.min(sp.width*.42,sp.height*(sp.left>W0*.4?.45:.4)),56,215)):100;
 const key=[W0,end,ic.x,ic.y,ir].join();
 if(!force&&M.key===key)return false;
 Object.assign(M,{key,W:W0,end,ic,ir,isle});
 const hf=M.hf=heightFn(ic,ir,isle),G=sampleGrid(hf,W0,end,W0<700?6:5),memo=new Map();
 const at=lv=>{const k=lv.toFixed(4);let r=memo.get(k);if(!r){r=iso(G,lv);memo.set(k,r)}return r};
 let s=`<defs><filter id="soft" x="-30%" y="-30%" width="160%" height="160%"><feGaussianBlur stdDeviation="2.4"/></filter></defs><rect class="w11" width="${W0}" height="${end}"/>`;
 for(let k=11;k>=1;k--)s+=`<path class="w${k-1}" fill-rule="evenodd" d="${dOf(at(C-k*STEP))}"/>`;
 let coast='';
 if(isle){LAND.forEach((l,k)=>{s+=`<path class="l${k}" fill-rule="evenodd" d="${dOf(at(C+l[0]))}"/>`});coast=dOf(at(C))}
 let mi='',ma='';for(let k=1;k<=26;k++){const d=dOf(at(C-k*LINE));if(k%2)mi+=d;else ma+=d}
 s+=`<path class="mi" d="${mi}"/><path class="ma" d="${ma}"/>`;
 if(isle)s+=`<path class="ll" d="${dOf(at(C+.14))+dOf(at(C+.26))+dOf(at(C+.4))}"/><path class="co" d="${coast}"/>`;
 const n=96,rb=new Float32Array(n);let rmax=0,over='';
 if(isle){
  for(let i=0;i<n;i++){const a=i/n*TAU,ca=Math.cos(a),sa=Math.sin(a);let last=0;for(let r=0;r<ir*1.7;r+=1.5)if(hf(ic.x+ca*r,ic.y+sa*r)>=C)last=r;rb[i]=last+1;if(rb[i]>rmax)rmax=rb[i]}
  const art=islandArt(hf,ic,ir);s+=art.under;over=art.over;
 }
 M.rb=rb;M.rbMax=rmax;
 M.colR=Math.max(...$$('.sec>.panel').map(e=>e.getBoundingClientRect().right));
 for(const el of[mapEl,canEl]){el.setAttribute('width',W0);el.setAttribute('height',end);el.setAttribute('viewBox',`0 0 ${W0} ${end}`)}
 mapEl.innerHTML=s;canEl.innerHTML=over;
 M.coast=new Path2D(coast);
 M.lines=[]; // contour lines cut into short pieces, so a ping only redraws the ones it touches
 for(let k=1;k<=26;k++)for(const l of at(C-k*LINE)){const s=simp(l);s.push(s[0]);for(let i=0;i<s.length-1;i+=8){const q=s.slice(i,i+9);let x=0,y=0,r=0;for(const c of q){x+=c[0]/q.length;y+=c[1]/q.length}for(const c of q)r=Math.max(r,Math.hypot(c[0]-x,c[1]-y));M.lines.push({q,x,y,r})}}
 const near=l=>{let x=0,y=0;for(const q of l){x+=q[0];y+=q[1]}return Math.hypot(x/l.length-ic.x,y/l.length-ic.y)<ir*2};
 M.surf=isle?[C-.012,C-.05,C-.1,C-.16].map(lv=>new Path2D(dOf(iso(G,lv).filter(near)))):[];
 M.cs=clamp(ir/240,.55,.85);M.ok=true;
 return true;
}

/* ---------- canvas, pointer and helpers ---------- */
const cv=$('#cv'),ctx=cv.getContext('2d'),cv2=$('#cv2'),ctx2=cv2.getContext('2d');
let W=document.documentElement.clientWidth,H=innerHeight,DPR=1,t=now(),running=false,tick=0,made=false,FA=null,FB=null;
const mqI=matchMedia('(min-width: 701px)');
let interactive=mqI.matches;
let saved=null;try{saved=localStorage.getItem('fv-motion')}catch(e){}
let motion=saved?saved==='1':!matchMedia('(prefers-reduced-motion: reduce)').matches;
let night=document.body.classList.contains('night'),NI=night?1:0;
const nm=(a,b)=>NI<.004?a:NI>.996?b:mix(a,b,NI);
const ptr={x:-999,y:-999,lx:0,ly:0,vx:0,vy:0,on:false,ui:false,last:-1e9};
function size(){W=document.documentElement.clientWidth;H=innerHeight;DPR=Math.min(devicePixelRatio||1,2);for(const c of[cv,cv2]){c.width=Math.round(W*DPR);c.height=Math.round(H*DPR)}CA.cv.width=W;CA.cv.height=H;ctx.setTransform(DPR,0,0,DPR,0,0);ctx2.setTransform(DPR,0,0,DPR,0,0)}
function shoreR(a){if(!M.isle)return 0;const rb=M.rb,n=rb.length;let k=((a/TAU)%1+1)%1*n;const i=Math.floor(k)%n,j=(i+1)%n;k-=Math.floor(k);return rb[i]+(rb[j]-rb[i])*k}
function inIsland(x,y,m){if(!M.isle)return false;const dx=x-M.ic.x,dy=y-M.ic.y,d2=dx*dx+dy*dy,R=M.rbMax+m;if(d2>R*R)return false;return Math.sqrt(d2)<shoreR(Math.atan2(dy,dx))+m}
function islandPush(p,m){if(!M.isle)return;const dx=p.x-M.ic.x,dy=p.y-M.ic.y,d=Math.hypot(dx,dy)||1;if(d>M.rbMax+m)return;const R=shoreR(Math.atan2(dy,dx))+m;if(d<R){p.x=M.ic.x+dx/d*R;p.y=M.ic.y+dy/d*R}}
const lurkX=()=>M.W-M.colR>220?(M.colR+M.W)/2:M.W*.8;
function smooth(pts){const p=new Path2D(),n=pts.length,m=(a,b)=>[(a[0]+b[0])/2,(a[1]+b[1])/2];const s=m(pts[n-1],pts[0]);p.moveTo(s[0],s[1]);for(let i=0;i<n;i++){const a=pts[i],q=m(a,pts[(i+1)%n]);p.quadraticCurveTo(a[0],a[1],q[0],q[1])}p.closePath();return p}
function taper(pts,w0,w1){const n=pts.length,L=[],R=[];for(let i=0;i<n;i++){const a=pts[Math.max(0,i-1)],b=pts[Math.min(n-1,i+1)];let dx=b[0]-a[0],dy=b[1]-a[1];const l=Math.hypot(dx,dy)||1;dx/=l;dy/=l;const w=w0+(w1-w0)*i/(n-1);L.push([pts[i][0]-dy*w,pts[i][1]+dx*w]);R.push([pts[i][0]+dy*w,pts[i][1]-dx*w])}
 const p=new Path2D();p.moveTo(L[0][0],L[0][1]);for(let i=1;i<n;i++)p.lineTo(L[i][0],L[i][1]);for(let i=n-1;i>=0;i--)p.lineTo(R[i][0],R[i][1]);p.closePath();return p}
/* a blurred shadow of a shape, cast down and to the right */
function softShadow(c,paths,dx,dy,blur,col){const OFF=6000;c.save();c.translate(-OFF,0);c.shadowColor=col;c.shadowBlur=blur*DPR;c.shadowOffsetX=(OFF+dx)*DPR;c.shadowOffsetY=dy*DPR;c.fillStyle='#000';for(const p of paths)c.fill(p);c.restore()}
/* soft round glow sprites for night mode, drawn additively */
const GL={};
function glow(col){if(GL[col])return GL[col];const c=document.createElement('canvas');c.width=c.height=64;const g=c.getContext('2d'),[r,gg,b]=hex(col),gr=g.createRadialGradient(32,32,0,32,32,32);gr.addColorStop(0,`rgba(${r},${gg},${b},1)`);gr.addColorStop(.3,`rgba(${r},${gg},${b},.4)`);gr.addColorStop(1,`rgba(${r},${gg},${b},0)`);g.fillStyle=gr;g.fillRect(0,0,64,64);return GL[col]=c}
function additive(a,fn){ctx.globalCompositeOperation='lighter';ctx.globalAlpha=a;fn();ctx.globalAlpha=1;ctx.globalCompositeOperation='source-over'}

/* ---------- light on the seabed: its own WebGL layer, because 2D canvas patterns are very slow in Firefox ---------- */
const CA={gl:null,cv:$('#sea'),data:null,key:'',u:{},S:200,N:16,
 make(){
  if(this.data)return;const S=this.S,N=this.N,D=new Uint8Array(S*S*N),P=[];srand(77);
  for(let gy=0;gy<4;gy++)for(let gx=0;gx<4;gx++)P.push({x:(gx+.15+rnd()*.7)*S/4,y:(gy+.15+rnd()*.7)*S/4,r:4+rnd()*5,p:rnd()*TAU,d:rnd()<.5?1:-1});
  for(let f=0,j=0;f<N;f++){
   const Q=P.map(q=>[q.x+Math.cos(q.p+q.d*f/N*TAU)*q.r,q.y+Math.sin(q.p+q.d*f/N*TAU)*q.r]);
   for(let y=0;y<S;y++)for(let x=0;x<S;x++){
    let a1=1e9,a2=1e9;for(let i=0;i<Q.length;i++){let dx=Math.abs(x-Q[i][0]),dy=Math.abs(y-Q[i][1]);if(dx>S/2)dx=S-dx;if(dy>S/2)dy=S-dy;const d=dx*dx+dy*dy;if(d<a1){a2=a1;a1=d}else if(d<a2)a2=d}
    const a=Math.max(0,1-(Math.sqrt(a2)-Math.sqrt(a1))/8);D[j++]=a*a*(3-2*a)*a*255;
   }
  }
  this.data=D;
  this.cv.addEventListener('webglcontextlost',e=>{e.preventDefault();this.gl=null});
  this.cv.addEventListener('webglcontextrestored',()=>this.init());
  this.init();
 },
 init(){
  const gl=this.cv.getContext('webgl2',{antialias:false,depth:false});if(!gl)return; // without WebGL the page simply has no shimmer
  const sh=(type,src)=>{const s=gl.createShader(type);gl.shaderSource(s,src);gl.compileShader(s);return s},pr=gl.createProgram();
  gl.attachShader(pr,sh(gl.VERTEX_SHADER,`#version 300 es
void main(){gl_Position=vec4(gl_VertexID==1?3.:-1.,gl_VertexID==2?3.:-1.,0.,1.);}`));
  gl.attachShader(pr,sh(gl.FRAGMENT_SHADER,`#version 300 es
precision highp float;precision highp sampler2DArray;
uniform sampler2DArray tiles;uniform sampler2D land;
uniform vec4 view;  // canvas height in pixels, pixels per CSS pixel, scroll position, strength
uniform vec4 drift; // offsets of the two layers
uniform vec4 box;   // left, top and size of the island mask, 0 when there is no island
uniform float fr;out vec4 col;
float light(vec2 p,float k){float f=fract(k),i=floor(k);return mix(texture(tiles,vec3(p,mod(i,16.))).r,texture(tiles,vec3(p,mod(i+1.,16.))).r,f);}
void main(){
 vec2 p=vec2(gl_FragCoord.x,view.x-gl_FragCoord.y)/view.y+vec2(0.,view.z),q=p-drift.zw;
 float c=cos(radians(28.)),s=sin(radians(28.));
 float a=view.w*light((p-drift.xy)/250.,fr),b=view.w*.55*light(vec2(q.x*c+q.y*s,q.y*c-q.x*s)/360.,fr+8.);
 a=a+b-a*b;
 if(box.z>0.){vec2 m=(p-box.xy)/box.z;if(all(greaterThan(m,vec2(0.)))&&all(lessThan(m,vec2(1.))))a*=1.-texture(land,m).a;}
 col=vec4(vec3(.925,1.,.98)*a,a);
}`));
  gl.linkProgram(pr);if(!gl.getProgramParameter(pr,gl.LINK_STATUS))return;
  gl.useProgram(pr);for(const n of['tiles','land','view','drift','box','fr'])this.u[n]=gl.getUniformLocation(pr,n);
  gl.uniform1i(this.u.tiles,0);gl.uniform1i(this.u.land,1);
  gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D_ARRAY,gl.createTexture());gl.pixelStorei(gl.UNPACK_ALIGNMENT,1);
  gl.texImage3D(gl.TEXTURE_2D_ARRAY,0,gl.R8,this.S,this.S,this.N,0,gl.RED,gl.UNSIGNED_BYTE,this.data);
  gl.texParameteri(gl.TEXTURE_2D_ARRAY,gl.TEXTURE_MIN_FILTER,gl.LINEAR);
  gl.activeTexture(gl.TEXTURE1);gl.bindTexture(gl.TEXTURE_2D,gl.createTexture());gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR);
  for(const w of[gl.TEXTURE_WRAP_S,gl.TEXTURE_WRAP_T])gl.texParameteri(gl.TEXTURE_2D,w,gl.CLAMP_TO_EDGE);
  this.key='';this.gl=gl;
 },
 mask(gl){ /* the island's outline, so the light stays off the sand */
  this.key=M.key;const r=M.rbMax+6,c=document.createElement('canvas');c.width=c.height=Math.ceil(r*2*DPR);
  const g=c.getContext('2d'),k=c.width/(r*2);g.setTransform(k,0,0,k,(r-M.ic.x)*k,(r-M.ic.y)*k);g.fill(M.coast);
  gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,c);
  gl.uniform4f(this.u.box,M.ic.x-r,M.ic.y-r,M.isle?r*2:0,0);
 },
 draw(sy){
  const gl=this.gl;if(!gl)return;
  if(this.key!==M.key)this.mask(gl);
  const A=clamp(.2-.12*((sy+H*.5)/2600),.08,.2)*(1-.72*NI);
  gl.viewport(0,0,this.cv.width,this.cv.height);
  gl.uniform4f(this.u.view,this.cv.height,this.cv.height/H,sy,A);
  gl.uniform4f(this.u.drift,t*.006,t*.004,-t*.005,t*.007);
  gl.uniform1f(this.u.fr,(t*.0035)%this.N);
  gl.drawArrays(gl.TRIANGLES,0,3);
 }
};
function drawSurf(){
 const k=1-.45*NI;ctx.lineJoin='round';ctx.strokeStyle=`rgba(255,255,255,${(.8*k).toFixed(3)})`;ctx.lineWidth=1.6;ctx.stroke(M.surf[0]);
 for(let i=1;i<M.surf.length;i++){const a=Math.max(0,Math.sin(t*.0013+i*1.1));ctx.strokeStyle=`rgba(255,255,255,${(a*a*.55*k).toFixed(3)})`;ctx.lineWidth=1.4;ctx.stroke(M.surf[i])}
}

/* ---------- the shark ---------- */
const SH={S:[],N:16,seg:9,ang:Math.PI,sp:2,mode:'patrol',mt:0,orb:1,wph:0,fx:0,fy:0,
 init(){this.seg=clamp(W/130,8,11);const x=W+90,y=M.ic.y+M.ir*1.25;this.S=Array.from({length:this.N},(_,i)=>({x:x+i*this.seg,y}));this.ang=Math.PI;this.mode='patrol'},
 startle(x,y){const h=this.S[0],d=Math.hypot(h.x-x,h.y-y);if(d<440){this.mode='startle';this.fx=(h.x-x)/(d||1);this.fy=(h.y-y)/(d||1);this.mt=t+900}},
 update(){
  const S=this.S,h=S[0],sy=scrollY,px=ptr.x,py=ptr.y+sy,act=ptr.on&&now()-ptr.last<6000;
  if(Math.abs(h.y-(sy+H/2))>H*1.7){const left=rnd()<.5,x0=left?-90:W+90,y0=sy+H*(.3+rnd()*.4);S.forEach((p,i)=>{p.x=x0+(left?-i:i)*this.seg;p.y=y0});this.ang=left?0:Math.PI}
  const land=act&&inIsland(px,py,4);
  if(this.mode==='startle'){if(t>this.mt)this.mode='patrol'}
  else if(!act)this.mode='patrol';
  else if(land)this.mode='isle';
  else if(ptr.ui)this.mode='lurk';
  else if(this.mode==='patrol'||this.mode==='isle'||this.mode==='lurk')this.mode='hunt';
  const d=Math.hypot(px-h.x,py-h.y);let tx,ty,spd,turn;
  switch(this.mode){
   case'startle':tx=h.x+this.fx*300;ty=h.y+this.fy*300;spd=5.6;turn=.11;break;
   case'hunt':tx=px+ptr.vx*12;ty=py+ptr.vy*12;spd=d>320?4:2.9;turn=.065;if(d<150){this.mode='circle';this.mt=t+1800+rnd()*2200}break;
   case'circle':{const a=Math.atan2(h.y-py,h.x-px)+.65*this.orb;tx=px+Math.cos(a)*100;ty=py+Math.sin(a)*100;spd=2.8;turn=.085;if(t>this.mt){this.mode='lunge';this.mt=t+650}else if(d>300)this.mode='hunt';break}
   case'lunge':tx=px;ty=py;spd=6.2;turn=.09;if(t>this.mt){this.mode='hunt';this.orb=rnd()<.5?1:-1}break;
   case'isle':{const a=Math.atan2(h.y-M.ic.y,h.x-M.ic.x)+.45*this.orb,R=shoreR(a)+62;tx=M.ic.x+Math.cos(a)*R;ty=M.ic.y+Math.sin(a)*R;spd=3;turn=.08;break}
   case'lurk':tx=lurkX()+Math.sin(t*.0007)*60;ty=clamp(py,sy+90,sy+H-90)+Math.sin(t*.0009)*80;spd=2.2;turn=.04;if(inIsland(tx,ty,100)){const a=Math.atan2(ty-M.ic.y,tx-M.ic.x),R=shoreR(a)+110;tx=M.ic.x+Math.cos(a)*R;ty=M.ic.y+Math.sin(a)*R}break;
   default:{
    if(Math.abs(M.ic.y-(sy+H/2))<H*.9){const a=Math.atan2(h.y-M.ic.y,h.x-M.ic.x)+.35*this.orb,R=shoreR(a)+85+Math.sin(t*.0004)*25;tx=M.ic.x+Math.cos(a)*R;ty=M.ic.y+Math.sin(a)*R}
    else{tx=lurkX()+Math.sin(t*.00021)*W*.1;ty=sy+H*(.5+.3*Math.sin(t*.00033+1.3))}
    spd=2;turn=.035;
   }
  }
  let want=Math.atan2(ty-h.y,tx-h.x);
  for(const L of[40,85]){if(inIsland(h.x+Math.cos(want)*L,h.y+Math.sin(want)*L,24)){const ra=Math.atan2(h.y-M.ic.y,h.x-M.ic.x),t1=ra+Math.PI/2,t2=ra-Math.PI/2;want=Math.abs(angD(t1,this.ang))<Math.abs(angD(t2,this.ang))?t1:t2;turn=Math.max(turn,.12);break}}
  this.ang+=clamp(angD(want,this.ang),-turn,turn)+Math.sin(t*.006)*.016;
  this.sp+=(spd-this.sp)*.06;this.wph+=.06+this.sp*.035;
  h.x+=Math.cos(this.ang)*this.sp;h.y+=Math.sin(this.ang)*this.sp;
  for(let i=1;i<S.length;i++){const a=S[i-1],b=S[i],ex=b.x-a.x,ey=b.y-a.y,dd=Math.hypot(ex,ey)||1;b.x=a.x+ex/dd*this.seg;b.y=a.y+ey/dd*this.seg}
  for(const p of S)islandPush(p,9);
 },
 build(){
  const S=this.S,N=S.length,sg=this.seg,dir=[],ws=[],Lp=[],Rp=[];
  for(let i=0;i<N;i++){const a=S[Math.max(0,i-1)],b=S[Math.min(N-1,i+1)];let dx=a.x-b.x,dy=a.y-b.y;const l=Math.hypot(dx,dy)||1;dx/=l;dy/=l;dir.push([dx,dy]);
   const u=i/(N-1),w=sg*1.3*(u<.24?.55+.45*Math.sin(u/.24*Math.PI/2):Math.max(.12,Math.pow(1-(u-.24)/.76,1.15)));ws.push(w);Lp.push([S[i].x-dy*w,S[i].y+dx*w]);Rp.push([S[i].x+dy*w,S[i].y-dx*w])}
  const nose=[S[0].x+dir[0][0]*sg*1.15,S[0].y+dir[0][1]*sg*1.15],tail=[S[N-1].x-dir[N-1][0]*sg*.3,S[N-1].y-dir[N-1][1]*sg*.3];
  const body=smooth([nose,...Lp.slice(0,N-1),tail,...Rp.slice(0,N-1).reverse()]);
  const bl=[],br=[];for(let i=1;i<N-3;i++){const w=ws[i]*.42,[dx,dy]=dir[i];bl.push([S[i].x-dy*w,S[i].y+dx*w]);br.push([S[i].x+dy*w,S[i].y-dx*w])}
  const band=smooth([[S[0].x,S[0].y],...bl,[S[N-3].x,S[N-3].y],...br.reverse()]);
  const fins=new Path2D(),tips=new Path2D();
  const fin=(i,s,out,back,rear)=>{const[dx,dy]=dir[i],nx=-dy*s,ny=dx*s,e=k=>[S[k].x+nx*ws[k]*.9,S[k].y+ny*ws[k]*.9],b1=e(i-1),b2=e(i+rear),tx=S[i].x+nx*(ws[i]+out)-dx*back,ty=S[i].y+ny*(ws[i]+out)-dy*back,c1=[b1[0]+nx*out*.75+dx*sg*.3,b1[1]+ny*out*.75+dy*sg*.3],c2=[(b2[0]+tx)/2+dx*sg*.45,(b2[1]+ty)/2+dy*sg*.45];
   fins.moveTo(b1[0],b1[1]);fins.quadraticCurveTo(c1[0],c1[1],tx,ty);fins.quadraticCurveTo(c2[0],c2[1],b2[0],b2[1]);fins.closePath();
   tips.moveTo(tx,ty);tips.lineTo(tx+(c1[0]-tx)*.28,ty+(c1[1]-ty)*.28);tips.lineTo(tx+(c2[0]-tx)*.32,ty+(c2[1]-ty)*.32);tips.closePath()};
  fin(4,1,sg*2.2,sg*2,2);fin(4,-1,sg*2.2,sg*2,2);fin(10,1,sg*.75,sg*.8,1);fin(10,-1,sg*.75,sg*.8,1);
  const T=S[N-1],sw=Math.sin(this.wph)*.28,[d0x,d0y]=dir[N-1],tdx=d0x*Math.cos(sw)-d0y*Math.sin(sw),tdy=d0x*Math.sin(sw)+d0y*Math.cos(sw),nx=-tdy,ny=tdx,P0=S[N-3],w3=ws[N-3]*.85;
  const up=[T.x-tdx*sg*2+nx*sg*1.55,T.y-tdy*sg*2+ny*sg*1.55],lo=[T.x-tdx*sg*1.35-nx*sg*1.05,T.y-tdy*sg*1.35-ny*sg*1.05],no=[T.x-tdx*sg*.6,T.y-tdy*sg*.6],cu=[T.x+nx*sg*.8,T.y+ny*sg*.8],cl=[T.x-nx*sg*.6,T.y-ny*sg*.6];
  fins.moveTo(P0.x+nx*w3,P0.y+ny*w3);fins.quadraticCurveTo(cu[0],cu[1],up[0],up[1]);fins.quadraticCurveTo(no[0]+nx*sg*.3-tdx*sg*.1,no[1]+ny*sg*.3-tdy*sg*.1,no[0],no[1]);fins.quadraticCurveTo(no[0]-nx*sg*.25-tdx*sg*.1,no[1]-ny*sg*.25-tdy*sg*.1,lo[0],lo[1]);fins.quadraticCurveTo(cl[0],cl[1],P0.x-nx*w3,P0.y-ny*w3);fins.closePath();
  const tri=(p,q,r)=>{tips.moveTo(p[0],p[1]);tips.lineTo(p[0]+(q[0]-p[0])*.3,p[1]+(q[1]-p[1])*.3);tips.lineTo(p[0]+(r[0]-p[0])*.3,p[1]+(r[1]-p[1])*.3);tips.closePath()};
  tri(up,cu,no);tri(lo,no,cl);
  const dors=new Path2D(),q=S[6],r=S[9],[qx,qy]=dir[6],dt=[r.x-dir[9][0]*sg*.6,r.y-dir[9][1]*sg*.6];
  dors.moveTo(S[5].x,S[5].y);dors.quadraticCurveTo(q.x-qy*sg*.42,q.y+qx*sg*.42,dt[0],dt[1]);dors.quadraticCurveTo(q.x+qy*sg*.12,q.y-qx*sg*.12,S[5].x,S[5].y);
  tips.moveTo(dt[0]+sg*.26,dt[1]);tips.arc(dt[0],dt[1],sg*.26,0,TAU);
  const gill=new Path2D();
  for(const s of[1,-1])for(let k=0;k<3;k++){const f=.35+k*.22,x=S[2].x+(S[3].x-S[2].x)*f,y=S[2].y+(S[3].y-S[2].y)*f,[dx,dy]=dir[2],w=ws[2]+(ws[3]-ws[2])*f,nx2=-dy*s,ny2=dx*s;gill.moveTo(x+nx2*w*.92,y+ny2*w*.92);gill.lineTo(x+nx2*w*.55-dx*sg*.12,y+ny2*w*.55-dy*sg*.12)}
  const eyes=[[S[1].x-dir[1][1]*ws[1]*.88,S[1].y+dir[1][0]*ws[1]*.88],[S[1].x+dir[1][1]*ws[1]*.88,S[1].y-dir[1][0]*ws[1]*.88]];
  return{body,band,fins,tips,dors,gill,eyes};
 },
 draw(P){
  const h=this.S[0],body=nm('#8fa8b1','#4a606c');ctx.lineJoin='round';
  ctx.fillStyle=nm('#7f99a4','#405664');ctx.fill(P.fins);
  ctx.fillStyle=body;ctx.fill(P.body);
  ctx.save();ctx.clip(P.body);ctx.fillStyle='rgba(30,54,66,.32)';ctx.fillRect(h.x-220,h.y-220,440,440);ctx.translate(-1.8,-2.4);ctx.fillStyle=body;ctx.fill(P.body);ctx.restore();
  ctx.fillStyle=nm('#7a939e','#3d5260');ctx.fill(P.band);
  ctx.fillStyle=nm('#6b8591','#364c58');ctx.fill(P.dors);
  ctx.fillStyle='#1d2a31';ctx.fill(P.tips);
  ctx.strokeStyle='rgba(25,45,56,.35)';ctx.lineWidth=1;ctx.lineCap='round';ctx.stroke(P.gill);
  ctx.strokeStyle='rgba(18,40,52,.5)';ctx.stroke(P.body);ctx.stroke(P.fins);
  if(NI>.02){const g=glow('#d4ff7a');additive(NI,()=>{for(const e of P.eyes)ctx.drawImage(g,e[0]-8,e[1]-8,16,16)})}
  ctx.fillStyle=nm('#141e24','#f4ffd6');for(const e of P.eyes){ctx.beginPath();ctx.arc(e[0],e[1],1.7,0,TAU);ctx.fill()}
 }
};

/* ---------- schools of fish ---------- */
class School{
 constructor(o){
  Object.assign(this,o);this.f=[];this.g=[];this.sph=rnd()*TAU;
  for(let i=0;i<this.n;i++){const[x,y]=this.spawn(),a=rnd()*TAU,k=.85+rnd()*.3,f={x,y,vx:Math.cos(a)*1.4,vy:Math.sin(a)*1.4,ph:rnd()*TAU,k,panic:0,c:[]};const L=this.len*k/3;for(let j=1;j<=3;j++)f.c.push({x:x-Math.cos(a)*L*j,y:y-Math.sin(a)*L*j});islandPush(f,20);this.f.push(f)}
 }
 update(follow,land){
  const F=this.f,sy=scrollY,px=ptr.x,py=ptr.y+sy,hd=SH.S[0],md=SH.S[6],z=this.zone();
  const mode=follow&&!land?'orbit':this.isle?'isle':'open';
  const wx=lurkX()+Math.sin(t*.00023+this.sph)*110,wy=clamp(sy+H*(.5+.25*Math.sin(t*.00037+this.sph)),z[0]+60,z[1]-60);
  for(const a of F){
   let fx=0,fy=0,ax=0,ay=0,cx=0,cy=0,n=0;
   for(const b of F){if(a===b)continue;const dx=b.x-a.x,dy=b.y-a.y,d2=dx*dx+dy*dy;if(d2<2600){ax+=b.vx;ay+=b.vy;cx+=b.x;cy+=b.y;n++;if(d2<484){const d=Math.sqrt(d2)||1,s=(22-d)/22;fx-=dx/d*s*.8;fy-=dy/d*s*.8}}}
   if(n){fx+=(ax/n-a.vx)*.045+(cx/n-a.x)*.0015;fy+=(ay/n-a.vy)*.045+(cy/n-a.y)*.0015}
   if(a.panic>0)a.panic--;
   else if(mode==='orbit'){const dx=px-a.x,dy=py-a.y,D=Math.hypot(dx,dy)||1,R=60*a.k;if(D>R*1.9){fx+=dx/D*.075;fy+=dy/D*.075}else{const r=(D-R)/R*.12;fx+=-dy/D*.07+dx/D*r;fy+=dx/D*.07+dy/D*r}}
   else if(mode==='isle'){const ra=Math.atan2(a.y-M.ic.y,a.x-M.ic.x)+.3,R=shoreR(ra)+(land?34:54)*a.k,dx=M.ic.x+Math.cos(ra)*R-a.x,dy=M.ic.y+Math.sin(ra)*R-a.y,D=Math.hypot(dx,dy)||1;fx+=dx/D*.06;fy+=dy/D*.06}
   else{const dx=wx-a.x,dy=wy-a.y,D=Math.hypot(dx,dy)||1;fx+=dx/D*.035;fy+=dy/D*.035}
   for(const[p,r]of[[hd,140],[md,100]]){const dx=a.x-p.x,dy=a.y-p.y,d=Math.hypot(dx,dy)||1;if(d<r){const k=(r-d)/r*.55;fx+=dx/d*k;fy+=dy/d*k;a.panic=Math.max(a.panic,8)}}
   if(inIsland(a.x+a.vx*10,a.y+a.vy*10,14)){const dx=a.x-M.ic.x,dy=a.y-M.ic.y,d=Math.hypot(dx,dy)||1;fx+=dx/d*.4;fy+=dy/d*.4}
   a.vx+=fx;a.vy+=fy;const sp=Math.hypot(a.vx,a.vy)||1,mx=2.5*a.k*(a.panic?2.1:1);
   if(sp>mx){a.vx*=mx/sp;a.vy*=mx/sp}else if(sp<1){a.vx/=sp;a.vy/=sp}
  }
  for(const a of F){
   a.x+=a.vx;a.y+=a.vy;a.ph+=.2+Math.hypot(a.vx,a.vy)*.12;islandPush(a,6);
   if(!this.isle&&mode==='open'&&Math.abs(a.y-wy)>H*1.4){a.x=rnd()<.5?-30:W+30;a.y=wy+(rnd()-.5)*H*.5;for(const q of a.c){q.x=a.x;q.y=a.y}}
   const L=this.len*a.k/3;let p=a;for(const q of a.c){const dx=q.x-p.x,dy=q.y-p.y,d=Math.hypot(dx,dy)||1;q.x=p.x+dx/d*L;q.y=p.y+dy/d*L;p=q}
  }
 }
 scatter(x,y){for(const a of this.f){const dx=a.x-x,dy=a.y-y,d=Math.hypot(dx,dy)||1;if(d<220){const k=(220-d)/220*6;a.vx+=dx/d*k;a.vy+=dy/d*k;a.panic=45+(rnd()*40|0)}}}
 prep(){
  const sy=scrollY;this.g=this.f.map(a=>{
   if(a.y<sy-60||a.y>sy+H+60)return null;
   const len=this.len*a.k,wid=this.wid*a.k,p=[a,...a.c],ws=[.62,1,.6,.2];let dx=a.vx,dy=a.vy;{const l=Math.hypot(dx,dy)||1;dx/=l;dy/=l}
   const dirs=[[dx,dy]];for(let i=1;i<4;i++){const ex=p[i-1].x-p[i].x,ey=p[i-1].y-p[i].y,l=Math.hypot(ex,ey)||1;dirs.push([ex/l,ey/l])}
   const L=[],R=[];for(let i=0;i<4;i++){const[ex,ey]=dirs[i],w=wid*ws[i];L.push([p[i].x-ey*w,p[i].y+ex*w]);R.push([p[i].x+ey*w,p[i].y-ex*w])}
   const e3=dirs[3],body=smooth([[a.x+dx*len*.22,a.y+dy*len*.22],L[0],L[1],L[2],L[3],[p[3].x-e3[0]*len*.04,p[3].y-e3[1]*len*.04],R[3],R[2],R[1],R[0]]);
   const fl=Math.sin(a.ph)*.38,ux=-e3[0]*Math.cos(fl)+e3[1]*Math.sin(fl),uy=-e3[0]*Math.sin(fl)-e3[1]*Math.cos(fl),nx=-uy,ny=ux,b=p[3],tail=new Path2D();
   tail.moveTo(b.x+nx*wid*.22,b.y+ny*wid*.22);tail.lineTo(b.x+ux*len*.34+nx*wid*1.05,b.y+uy*len*.34+ny*wid*1.05);tail.quadraticCurveTo(b.x+ux*len*.2,b.y+uy*len*.2,b.x+ux*len*.34-nx*wid*1.05,b.y+uy*len*.34-ny*wid*1.05);tail.lineTo(b.x-nx*wid*.22,b.y-ny*wid*.22);tail.closePath();
   return{body,tail,dx,dy,len,wid,p};
  });
 }
 shadows(){ctx.save();ctx.translate(9,12);ctx.fillStyle=`rgba(6,44,60,${(.15*(1-.5*NI)).toFixed(3)})`;for(const g of this.g)if(g){ctx.fill(g.body);ctx.fill(g.tail)}ctx.restore()}
 glows(){if(NI<.02||!this.pal.glow)return;const gl=glow(this.pal.glow);additive(NI*.3,()=>{for(let i=0;i<this.f.length;i++){const g=this.g[i];if(!g)continue;const a=this.f[i],x=(a.x+g.p[1].x)/2,y=(a.y+g.p[1].y)/2,s=g.len*3.2;ctx.drawImage(gl,x-s/2,y-s/2,s,s)}})}
 draw(){
  const P=this.pal,body=nm(P.body,P.nbody),tail=nm(P.tail,P.ntail),back=nm(P.back,P.nback);ctx.lineCap='round';
  for(let i=0;i<this.f.length;i++){
   const a=this.f[i],g=this.g[i];if(!g)continue;
   const ang=Math.atan2(g.dy,g.dx),qx=a.x*.55+g.p[1].x*.45,qy=a.y*.55+g.p[1].y*.45,nx=-g.dy,ny=g.dx;
   ctx.fillStyle=P.fin;for(const s of[-1,1]){ctx.beginPath();ctx.ellipse(qx+nx*s*g.wid*.95,qy+ny*s*g.wid*.95,g.wid*.72,g.wid*.3,ang+s*(2.3+.35*Math.sin(a.ph*1.3)),0,TAU);ctx.fill()}
   ctx.fillStyle=tail;ctx.fill(g.tail);
   ctx.fillStyle=body;ctx.fill(g.body);
   ctx.save();ctx.clip(g.body);ctx.fillStyle=P.shade;ctx.fillRect(a.x-40,a.y-40,80,80);ctx.translate(-1.3,-1.7);ctx.fillStyle=body;ctx.fill(g.body);ctx.restore();
   ctx.strokeStyle=back;ctx.lineWidth=P.bw*a.k;ctx.beginPath();ctx.moveTo(a.x+g.dx*g.len*.05,a.y+g.dy*g.len*.05);ctx.quadraticCurveTo(g.p[1].x,g.p[1].y,g.p[2].x,g.p[2].y);ctx.stroke();
   ctx.strokeStyle='rgba(30,34,20,.28)';ctx.lineWidth=.7;ctx.stroke(g.body);
   if(NI>.02&&P.glow){ctx.globalAlpha=NI*.6;ctx.strokeStyle=P.glow;ctx.lineWidth=1;ctx.stroke(g.body);ctx.globalAlpha=1}
   ctx.fillStyle='#16222a';for(const s of[-1,1]){ctx.beginPath();ctx.arc(a.x+g.dx*g.len*.08+nx*s*g.wid*.5,a.y+g.dy*g.len*.08+ny*s*g.wid*.5,1.1,0,TAU);ctx.fill()}
  }
 }
}
const TANG={body:'#ffd23f',nbody:'#b59a45',shade:'rgba(196,112,0,.32)',back:'#fff2a8',nback:'#d8c98c',bw:1.3,tail:'#f2ad00',ntail:'#a8852c',fin:'rgba(255,240,170,.85)',glow:null};
const BLUE={body:'#3d73e0',nbody:'#2f5bb4',shade:'rgba(8,22,72,.4)',back:'#122046',nback:'#8fe6ff',bw:2.6,tail:'#ffcf33',ntail:'#d6b040',fin:'rgba(180,205,255,.7)',glow:'#5fd4ff'};

/* ---------- crabs on the beach ---------- */
const CR={c:[],
 init(){srand(17);this.c=Array.from({length:M.ir>120?4:3},(_,i)=>({th:i/4*TAU+rnd()*.8,dir:rnd()<.5?-1:1,sp:.3,ph:rnd()*TAU,pause:0,claw:0,fr:0,x:0,y:0}))},
 update(){
  const py=ptr.y+scrollY;
  for(const c of this.c){
   const r=shoreR(c.th)-7*M.cs;c.x=M.ic.x+Math.cos(c.th)*r;c.y=M.ic.y+Math.sin(c.th)*r;
   const dx=ptr.x-c.x,dy=py-c.y;
   if(ptr.on&&Math.hypot(dx,dy)<85){c.dir=(-Math.sin(c.th)*dx+Math.cos(c.th)*dy)>0?-1:1;c.fr=40;c.pause=0}
   if(c.fr>0){c.fr--;c.sp=2.2}else c.sp=.32;
   if(c.pause>0){c.pause--;if(rnd()<.01)c.claw=1}
   else{c.th+=c.dir*c.sp/Math.max(20,r);c.ph+=.32*c.sp+.08;if(c.fr<=0&&rnd()<.005)c.pause=60+(rnd()*200|0);if(c.fr<=0&&rnd()<.003)c.dir*=-1}
   c.claw*=.93;
  }
  for(const a of this.c)for(const b of this.c){if(a!==b){const d=angD(a.th,b.th);if(Math.abs(d)<.2)a.th+=d>0?.004:-.004}}
 },
 snap(x,y){for(const c of this.c){const dx=x-c.x,dy=y-c.y;if(Math.hypot(dx,dy)<130){c.claw=1;c.pause=0;c.dir=(-Math.sin(c.th)*dx+Math.cos(c.th)*dy)>0?-1:1;c.fr=50}}},
 draw(){const K={leg:nm('#c8432a','#7f3b45'),shell:nm('#f0613d','#9a4b55'),claw:nm('#ef5f3d','#964a54'),sh:(.22*(1-.4*NI)).toFixed(3),hl:NI>.5?'rgba(210,180,200,.35)':'rgba(255,196,165,.55)'};for(const c of this.c)drawCrab(c,M.cs,K)}
};
function drawCrab(c,s,K){
 ctx.save();ctx.translate(c.x,c.y);
 ctx.fillStyle=`rgba(70,45,10,${K.sh})`;ctx.beginPath();ctx.ellipse(2.5*s,3.5*s,12*s,9*s,0,0,TAU);ctx.fill();
 ctx.rotate(c.th+Math.PI/2);ctx.scale(s,s);ctx.lineCap='round';ctx.lineJoin='round';
 for(const side of[-1,1])for(let i=0;i<4;i++){
  const ph=c.ph+i*1.6+(side>0?Math.PI:0),lift=Math.sin(ph),sw=Math.cos(ph)*1.4;
  const hx=side*6.5,hy=-4.5+i*2.6,kx=side*(12.5+lift*.8),ky=-7+i*3.6+sw,fx=side*16.5,fy=-3+i*4.4+sw*1.4;
  ctx.strokeStyle=K.leg;ctx.lineWidth=2.1;ctx.beginPath();ctx.moveTo(hx,hy);ctx.lineTo(kx,ky);ctx.stroke();ctx.lineWidth=1.5;ctx.beginPath();ctx.moveTo(kx,ky);ctx.lineTo(fx,fy);ctx.stroke();
 }
 const cl=c.claw;
 for(const side of[-1,1]){
  ctx.strokeStyle=K.leg;ctx.lineWidth=2.4;ctx.beginPath();ctx.moveTo(side*4.5,-8);ctx.lineTo(side*8.5,-12.5);ctx.stroke();
  ctx.fillStyle=K.claw;ctx.beginPath();ctx.ellipse(side*9.2,-14.6,3.8,3.1,side*.35,0,TAU);ctx.fill();
  ctx.save();ctx.translate(side*9.6,-16.8);ctx.rotate(side*(.18+cl*.55));ctx.beginPath();ctx.ellipse(-side*1.1,-2.3,1.5,2.9,0,0,TAU);ctx.fill();ctx.restore();
  ctx.save();ctx.translate(side*9.6,-16.8);ctx.rotate(side*(-.25-cl*.45));ctx.beginPath();ctx.ellipse(side*1.3,-2.1,1.4,2.6,0,0,TAU);ctx.fill();ctx.restore();
 }
 ctx.strokeStyle=K.leg;ctx.lineWidth=1.5;for(const side of[-1,1]){ctx.beginPath();ctx.moveTo(side*2.6,-10.5);ctx.lineTo(side*3.4,-13.4);ctx.stroke()}
 const shell=new Path2D();shell.ellipse(0,-4,10.2,7.6,0,0,TAU);
 ctx.fillStyle=K.shell;ctx.fill(shell);
 ctx.fillStyle=K.hl;ctx.beginPath();ctx.ellipse(-2.5,-7,5,2.6,-.2,0,TAU);ctx.fill();
 ctx.fillStyle='rgba(255,220,195,.6)';for(const[x,y]of[[3.5,-2],[-4,-1.5],[1,-6.5]]){ctx.beginPath();ctx.arc(x,y,.9,0,TAU);ctx.fill()}
 ctx.strokeStyle='rgba(140,30,15,.45)';ctx.lineWidth=1;ctx.stroke(shell);
 for(const side of[-1,1]){ctx.fillStyle='#1b2329';ctx.beginPath();ctx.arc(side*3.4,-14,1.7,0,TAU);ctx.fill();ctx.fillStyle='#fff';ctx.beginPath();ctx.arc(side*3.4+.5,-14.5,.5,0,TAU);ctx.fill()}
 ctx.restore();
}

/* ---------- the octopus: startled, then gone ---------- */
const INK=[],SPOTS=[[15,3,1.8],[9,-4,1.4],[19,-1,1.3],[6,4,1.2],[13,-6,1]];
const OC={o:null,
 place(){
  const f=$('#contact .panel'),hx=Math.round(M.W*.64),hy=Math.round(Math.min(docY(f)+f.offsetHeight+140,M.end-70));
  const k=clamp(Math.floor((C-M.hf(hx,hy))/STEP),0,11),col={c1d:WATER[k],c2d:mix(WATER[k],'#0b3442',.24),c1n:NWATER[k],c2n:mix(NWATER[k],'#000000',.25)};
  if(!this.o)this.o={hx,hy,x:hx,y:hy,st:'hidden',rev:0,swim:0,flare:0,sur:0,su:0,ang:0,vx:0,vy:0,np:0,until:0,side:1,...col};
  else{Object.assign(this.o,{hx,hy},col);if(this.o.st==='hidden'||this.o.st==='settle'){this.o.x=hx;this.o.y=hy}}
 },
 hit(x,y){const o=this.o;return!!o&&(o.st==='hidden'||o.st==='settle')&&Math.hypot(x-o.x,y-o.y)<32},
 trigger(){const o=this.o;if(!o||!(o.st==='hidden'||o.st==='settle'))return;o.st='surprise';o.su=t+1100},
 jet(){
  const o=this.o;o.side=o.x<W/2?-1:1;o.ang=(o.side<0?Math.PI:0)+(rnd()-.5)*.5;o.st='jet';o.np=0;
  for(let i=0;i<20;i++)INK.push({x:o.x+(rnd()-.5)*12,y:o.y+(rnd()-.5)*12,vx:(rnd()-.5)*1.2-Math.cos(o.ang)*.9,vy:(rnd()-.5)*1.2-Math.sin(o.ang)*.9,r:5+rnd()*7,a:.85});
 },
 update(){
  const o=this.o;if(!o)return;
  if(o.st!=='surprise')o.sur*=.9;
  switch(o.st){
   case'hidden':o.rev*=.94;o.swim*=.9;o.x+=(o.hx-o.x)*.1;o.y+=(o.hy-o.y)*.1;break;
   case'settle':o.rev=Math.max(0,o.rev-.012);o.swim*=.9;o.x+=(o.hx-o.x)*.1;o.y+=(o.hy-o.y)*.1;if(o.rev<.02)o.st='hidden';break;
   case'surprise':o.rev+=(1-o.rev)*.25;o.sur+=(1-o.sur)*.2;o.swim*=.9;o.x+=(o.hx-o.x)*.1;o.y+=(o.hy-o.y)*.1;if(t>o.su)this.jet();break;
   case'jet':o.rev+=(1-o.rev)*.3;o.swim+=(1-o.swim)*.2;if(t>o.np){o.vx+=Math.cos(o.ang)*7;o.vy+=Math.sin(o.ang)*7;o.np=t+420;o.flare=1}o.flare*=.9;
    if(o.x<-180||o.x>W+180){o.st='away';o.until=t+4500+rnd()*2500;o.vx=o.vy=0}break;
   case'away':if(t>o.until){o.st='return';o.x=o.side<0?-90:W+90;o.y=o.hy+(rnd()-.5)*140;o.ang=Math.atan2(o.hy-o.y,o.hx-o.x)}break;
   case'return':{const dx=o.hx-o.x,dy=o.hy-o.y,d=Math.hypot(dx,dy);o.ang=lerpA(o.ang,Math.atan2(dy,dx),.06);const sp=Math.min(2,d*.03+.4);o.vx+=(Math.cos(o.ang)*sp-o.vx)*.08;o.vy+=(Math.sin(o.ang)*sp-o.vy)*.08;o.swim+=(1-o.swim)*.08;o.rev+=(1-o.rev)*.1;o.flare=.3+.3*Math.sin(t*.008);if(d<5){o.st='settle';o.vx=o.vy=0}break}
  }
  if(o.st==='jet'||o.st==='return'){o.vx*=.955;o.vy*=.955;o.x+=o.vx;o.y+=o.vy}
 },
 draw(){
  const o=this.o;if(!o||o.st==='away'||o.y<scrollY-80||o.y>scrollY+H+80)return;
  const rv=o.rev,sw=o.swim,su=o.sur,c1=nm(o.c1d,o.c1n),c2=nm(o.c2d,o.c2n);
  const body=mix(c1,nm('#e4566c','#b5497f'),rv),dark=mix(c2,nm('#b53e58','#7d2c60'),rv),spot=mix(c2,nm('#ffc4b0','#a6f6ff'),rv),eye=mix(c1,'#f7ead2',.3+.7*rv);
  let hx=0,hy=0;
  if(o.st==='surprise'){const p=clamp(1-(o.su-t)/1100,0,1);hy=-7*Math.sin(Math.min(1,p*3.2)*Math.PI);if(p>.3)hx=Math.sin(t*.09)*1.3}
  ctx.save();ctx.translate(o.x,o.y);
  ctx.fillStyle=`rgba(6,44,60,${((.05+.1*rv)*(1-.4*NI)).toFixed(3)})`;ctx.beginPath();ctx.ellipse(4,6,22+sw*8,17,0,0,TAU);ctx.fill();
  ctx.translate(hx,hy);const pf=1+.13*su;ctx.scale(pf,pf);
  const md=lerpA(-Math.PI/2+.35,o.ang,sw);
  for(let i=0;i<8;i++){
   const rest=md+Math.PI+(i-3.5)*(.6+.24*su),trail=o.ang+Math.PI+(i-3.5)*(.07+.16*o.flare);
   let a=lerpA(rest,trail,sw),x=Math.cos(md)*3,y=Math.sin(md)*3;const L=(25+(i%3)*2.5)*(1+sw*.45+su*.1),sg=L/9,pts=[[x,y]];
   for(let k=1;k<=9;k++){
    a+=sw>.35?Math.sin(t*.011+k*.65+i)*.12:(k>4?(k-4)*.09*(i%2?1:-1):0)*(1-su)+(k>5?(i<4?-1:1)*.13*su:0)+Math.sin(t*(.0021+.012*su)+i*1.3+k*.45)*.05*(1+su);
    x+=Math.cos(a)*sg;y+=Math.sin(a)*sg;pts.push([x,y]);
   }
   ctx.fillStyle=i%2?body:dark;ctx.fill(taper(pts,3.4,.6));
  }
  ctx.rotate(md);const mant=new Path2D();mant.ellipse(10+sw*3,0,13+sw*3,9.8-sw*1.3,0,0,TAU);
  ctx.fillStyle=body;ctx.fill(mant);
  ctx.fillStyle=`rgba(255,255,255,${(.1+.1*rv).toFixed(3)})`;ctx.beginPath();ctx.ellipse(13+sw*3,-3.5,7,3,0,0,TAU);ctx.fill();
  ctx.fillStyle=spot;for(const[sx,sy2,r]of SPOTS){ctx.beginPath();ctx.arc(sx+sw*3,sy2,r,0,TAU);ctx.fill()}
  if(NI>.02&&rv>.05){const g=glow('#8ff6ff');additive(NI*rv*.7,()=>{for(const[sx,sy2,r]of SPOTS)ctx.drawImage(g,sx+sw*3-r*3,sy2-r*3,r*6,r*6)})}
  const blink=o.st==='hidden'&&(t%4300)<150,er=3.3+1.5*su;
  for(const s of[-1,1]){
   ctx.fillStyle=eye;ctx.beginPath();ctx.arc(1.5,s*7.6,er,0,TAU);ctx.fill();
   if(blink){ctx.strokeStyle=dark;ctx.lineWidth=1.4;ctx.beginPath();ctx.moveTo(-1.5,s*7.6);ctx.lineTo(4.5,s*7.6);ctx.stroke()}
   else if(su>.45){ctx.fillStyle='#141c24';ctx.beginPath();ctx.arc(1.8,s*7.6,1.25,0,TAU);ctx.fill()}
   else{ctx.fillStyle='#141c24';ctx.fillRect(-.3,s*7.6-.65,3.6,1.3)}
  }
  ctx.restore();
 }
};
function inkUpdate(){for(let i=INK.length-1;i>=0;i--){const p=INK[i];p.x+=p.vx;p.y+=p.vy;p.vx*=.96;p.vy*=.96;p.r+=.22;p.a-=.0055;if(p.a<=0)INK.splice(i,1)}}
function inkDraw(){for(const p of INK){const g=ctx.createRadialGradient(p.x,p.y,0,p.x,p.y,p.r);g.addColorStop(0,`rgba(8,12,22,${(p.a*.65).toFixed(3)})`);g.addColorStop(1,'rgba(8,12,22,0)');ctx.fillStyle=g;ctx.beginPath();ctx.arc(p.x,p.y,p.r,0,TAU);ctx.fill()}}

/* ---------- glowing plankton at night ---------- */
const PL=[];
function plSpawn(x,y,n,s,v){for(let i=0;i<n;i++){if(PL.length>360)PL.shift();PL.push({x:x+(rnd()-.5)*s,y:y+(rnd()-.5)*s,vx:(rnd()-.5)*v,vy:(rnd()-.5)*v,l:0,m:50+rnd()*70,k:.6+rnd()*.6})}}
function plUpdate(){
 if(NI>.05){
  const sy=scrollY;
  if(ptr.on&&!ptr.ui){const sp=Math.hypot(ptr.vx,ptr.vy);if(sp>1.2&&!inIsland(ptr.x,ptr.y+sy,0))plSpawn(ptr.x,ptr.y+sy,Math.min(4,1+(sp/7|0)),14,.6)}
  if(SH.sp>1.6&&rnd()<.8){const q=SH.S[8+(rnd()*7|0)];plSpawn(q.x,q.y,1,10,.4)}
  for(const S of[FA,FB]){if(rnd()<.35){const a=S.f[rnd()*S.f.length|0];plSpawn(a.c[2].x,a.c[2].y,1,4,.3)}}
  if(rnd()<.25){const x=rnd()*W,y=sy+rnd()*H;if(!inIsland(x,y,6))plSpawn(x,y,1,0,.15)}
 }
 for(let i=PL.length-1;i>=0;i--){const p=PL[i];p.l++;p.x+=p.vx;p.y+=p.vy;p.vx*=.97;p.vy*=.97;if(p.l>p.m)PL.splice(i,1)}
}
function plDraw(){
 if(!PL.length||NI<.02)return;const g=glow('#8af7e8');
 additive(1,()=>{for(const p of PL){const a=Math.sin(Math.PI*p.l/p.m)*NI*p.k;if(a<.01)continue;ctx.globalAlpha=Math.min(1,a);const s=9*p.k+3;ctx.drawImage(g,p.x-s/2,p.y-s/2,s,s)}});
}

/* ---------- sonar ---------- */
const PINGS=[];
function pingUpdate(){
 for(const p of PINGS){p.r+=6;p.a*=.975;const o=OC.o,d=o?Math.hypot(o.x-p.x,o.y-p.y):1e9;if(o&&o.st==='hidden'&&d<130&&Math.abs(d-p.r)<14)OC.trigger()}
 for(let i=PINGS.length-1;i>=0;i--)if(PINGS[i].a<.04)PINGS.splice(i,1);
}
function drawPings(){
 if(!PINGS.length)return;const[r,g,b]=hex(nm('#ffffff','#5fe6ff')),sy=scrollY;
 for(const p of PINGS){
  const gr=ctx.createRadialGradient(p.x,p.y,Math.max(0,p.r-34),p.x,p.y,p.r+34);gr.addColorStop(0,`rgba(${r},${g},${b},0)`);gr.addColorStop(.5,`rgba(${r},${g},${b},${p.a.toFixed(3)})`);gr.addColorStop(1,`rgba(${r},${g},${b},0)`);
  ctx.strokeStyle=gr;ctx.lineWidth=1.6;ctx.beginPath();
  for(const s of M.lines){
   if(s.y+s.r<sy||s.y-s.r>sy+H||Math.abs(Math.hypot(s.x-p.x,s.y-p.y)-p.r)>34+s.r)continue;
   ctx.moveTo(s.q[0][0],s.q[0][1]);for(let i=1;i<s.q.length;i++)ctx.lineTo(s.q[i][0],s.q[i][1]);
  }
  ctx.stroke();
  /* the ring stays in the water: the part that would cross the island is left out */
  ctx.strokeStyle=`rgba(255,255,255,${Math.min(1,p.a*1.1).toFixed(3)})`;ctx.lineWidth=2.2;ctx.beginPath();
  const n=Math.max(48,Math.ceil(p.r*1.3));let pen=false;
  for(let i=0;i<=n;i++){const a=i/n*TAU,x=p.x+Math.cos(a)*p.r,y=p.y+Math.sin(a)*p.r;if(inIsland(x,y,0)){pen=false;continue}if(pen)ctx.lineTo(x,y);else{ctx.moveTo(x,y);pen=true}}
  ctx.stroke();
 }
}

/* ---------- the shark seen faintly through the cards ---------- */
function overlay(P){
 ctx2.clearRect(0,0,W,H);
 const h=SH.S[0],sy=scrollY,hy=h.y-sy,rs=M.panels.map(e=>e.getBoundingClientRect()).filter(r=>r.bottom>0&&r.top<H&&h.x>r.left-180&&h.x<r.right+180&&hy>r.top-180&&hy<r.bottom+180);
 if(!rs.length)return;
 const[r,g,b]=hex(nm('#0b3442','#00060c'));
 ctx2.save();ctx2.beginPath();for(const q of rs)ctx2.rect(q.left,q.top,q.width,q.height);ctx2.clip();
 ctx2.translate(0,-sy);softShadow(ctx2,[P.body,P.fins],0,0,5,`rgba(${r},${g},${b},${(.09+.17*NI).toFixed(3)})`);ctx2.restore();
}

/* ---------- loop ---------- */
function step(){
 const py=ptr.y+scrollY,act=ptr.on&&now()-ptr.last<6000&&!ptr.ui,land=act&&inIsland(ptr.x,py,4),zA=py<M.split;
 SH.update();FA.update(act&&zA,land);FB.update(act&&!zA,land);CR.update();OC.update();pingUpdate();inkUpdate();plUpdate();
}
function render(){
 ctx.setTransform(DPR,0,0,DPR,0,0);ctx.clearRect(0,0,W,H);
 const sy=scrollY;CA.draw(sy);ctx.save();ctx.translate(0,-sy);
 const iv=M.isle&&M.ic.y+M.ir*2>sy&&M.ic.y-M.ir*2<sy+H;
 if(iv)drawSurf();
 drawPings();
 OC.draw();inkDraw();
 FA.prep();FB.prep();const P=SH.build();
 FA.shadows();FB.shadows();softShadow(ctx,[P.body,P.fins],18,26,9,`rgba(6,44,60,${(.26*(1-.45*NI)).toFixed(3)})`);
 FA.glows();FB.glows();plDraw();
 if(iv)CR.draw();
 FA.draw();FB.draw();SH.draw(P);
 ctx.restore();
 overlay(P);
}
/* the creatures move in fixed steps of 1/60 s, so their speed does not depend on how fast the browser draws */
const TICK=1000/60;let lastTs=0,owed=0;
function frame(ts){
 const dt=lastTs?ts-lastTs:TICK;lastTs=ts;let n;
 if(Math.abs(dt-TICK)<3)n=1;else{owed+=Math.min(dt,100);n=Math.floor(owed/TICK+.01);owed=Math.max(0,owed-n*TICK)}
 if(n&&M.ok&&M.isle&&made){
  const mx=(ptr.x-ptr.lx)/n,my=(ptr.y-ptr.ly)/n;ptr.lx=ptr.x;ptr.ly=ptr.y;
  if(ptr.on&&++tick%8===0){const el=document.elementFromPoint(ptr.x,ptr.y);ptr.ui=!!(el&&el.closest('.panel,.nav'))}
  for(let i=0;i<n;i++){
   t+=TICK;ptr.vx+=(mx-ptr.vx)*.25;ptr.vy+=(my-ptr.vy)*.25;
   step();
  }
  render();
 }
 if(motion&&interactive)requestAnimationFrame(frame);else{running=false;lastTs=0}
}
function click(x,y){
 if(OC.hit(x,y)){OC.trigger();return}
 if(inIsland(x,y,0)){CR.snap(x,y);return}
 PINGS.push({x,y,r:0,a:.9});FA.scatter(x,y);FB.scatter(x,y);SH.startle(x,y);
}
function ensureCreatures(){
 if(made||!M.ok||!M.isle)return;made=true;srand(5);SH.init();
 FA=new School({n:12,len:21,wid:6.2,pal:TANG,isle:true,zone:()=>[0,M.split],spawn:()=>{const a=rnd()*TAU,R=shoreR(a)+50+rnd()*60;return[M.ic.x+Math.cos(a)*R,M.ic.y+Math.sin(a)*R]}});
 FB=new School({n:10,len:22,wid:6.6,pal:BLUE,isle:false,zone:()=>[M.split,M.end-100],spawn:()=>[lurkX()+(rnd()-.5)*160,M.split+200+rnd()*300]});
 CR.init();OC.place();setTimeout(()=>CA.make(),40);
}

/* ---------- motion, night, layout, navigation ---------- */
const PAUSE='<svg viewBox="0 0 16 16" aria-hidden="true"><rect x="3" y="2" width="3.5" height="12" rx="1" fill="currentColor"/><rect x="9.5" y="2" width="3.5" height="12" rx="1" fill="currentColor"/></svg>';
const PLAY='<svg viewBox="0 0 16 16" aria-hidden="true"><path d="M4 2.5v11l9-5.5z" fill="currentColor"/></svg>';
const MOON='<svg viewBox="0 0 16 16" aria-hidden="true"><path d="M13.6 10.4A6 6 0 0 1 5.6 2.4a6 6 0 1 0 8 8z" fill="currentColor"/></svg>';
const SUN='<svg viewBox="0 0 16 16" aria-hidden="true"><circle cx="8" cy="8" r="3.2" fill="currentColor"/><path d="M8 1v1.6M8 13.4V15M1 8h1.6M13.4 8H15M3 3l1.1 1.1M11.9 11.9L13 13M3 13l1.1-1.1M11.9 4.1L13 3" stroke="currentColor" stroke-width="1.6" stroke-linecap="round"/></svg>';
const mbtn=$('.motion'),nbtn=$('.nightb'),nav=$('.nav'),menuB=$('.menu');
function refresh(){
 document.body.classList.toggle('static',!interactive);document.body.classList.toggle('still',!interactive||!motion);
 if(interactive&&motion){rebuild();if(M.ok&&M.isle){ensureCreatures();if(!running&&made){running=true;requestAnimationFrame(frame)}}}
 else{ctx.clearRect(0,0,W,H);ctx2.clearRect(0,0,W,H)}
}
function setMotion(on,save){motion=on;const l=on?'Pause animation':'Play animation';mbtn.setAttribute('aria-label',l);mbtn.title=l;mbtn.innerHTML=on?PAUSE:PLAY;if(save){try{localStorage.setItem('fv-motion',on?'1':'0')}catch(e){}}refresh()}
/* day and night swap at once: fading the colours makes Firefox repaint the whole map on every frame */
function setNight(on,save){night=on;NI=on?1:0;document.body.classList.toggle('night',on);nbtn.setAttribute('aria-pressed',on?'true':'false');nbtn.innerHTML=on?SUN:MOON;if(running&&made)render();if(save){try{localStorage.setItem('fv-night',on?'1':'0')}catch(e){}}}
function setMenu(open){nav.classList.toggle('open',open);menuB.setAttribute('aria-expanded',open?'true':'false');menuB.textContent=open?'Close':'Menu'}
function rebuild(force){if(buildMap(force)){M.split=docY($('#about'));M.panels=$$('.panel');if(made){OC.place();SH.seg=clamp(W/130,8,11)}}}
function spy(){
 const links=$$('.nav a.l[href^="#"]');let act=null;
 for(const a of links){const el=$(a.getAttribute('href'));if(el&&el.getBoundingClientRect().top<150)act=a}
 if(scrollY+innerHeight>=document.documentElement.scrollHeight-4)act=links[links.length-1];
 for(const a of links){if(a===act)a.setAttribute('aria-current','location');else a.removeAttribute('aria-current')}
}
mbtn.addEventListener('click',()=>setMotion(!motion,true));
nbtn.addEventListener('click',()=>setNight(!night,true));
menuB.addEventListener('click',()=>setMenu(!nav.classList.contains('open')));
$$('.nav a.l').forEach(a=>a.addEventListener('click',()=>setMenu(false)));
addEventListener('keydown',e=>{if(e.key==='Escape'&&nav.classList.contains('open')){setMenu(false);menuB.focus()}});
addEventListener('pointermove',e=>{if(e.pointerType&&e.pointerType!=='mouse')return;ptr.x=e.clientX;ptr.y=e.clientY;ptr.on=true;ptr.last=now();ptr.ui=!!e.target.closest?.('.panel,.nav')},{passive:true});
document.documentElement.addEventListener('mouseleave',()=>{ptr.on=false});
addEventListener('pointerdown',e=>{if((e.pointerType&&e.pointerType!=='mouse')||!interactive||!motion||!made||e.button!==0||e.target.closest?.('a,button,.panel,.nav'))return;ptr.x=e.clientX;ptr.y=e.clientY;ptr.on=true;ptr.last=now();click(e.clientX,e.clientY+scrollY)});
addEventListener('resize',size);
addEventListener('scroll',spy,{passive:true});
mqI.addEventListener('change',()=>{interactive=mqI.matches;size();refresh()});
let rt=0;new ResizeObserver(()=>{clearTimeout(rt);rt=setTimeout(()=>{rebuild();refresh()},120)}).observe($('main'));
size();rebuild(true);spy();setNight(night,false);setMotion(motion,false);
}
