'use strict';
const path=require('node:path'),{pathToFileURL}=require('node:url'),assert=require('node:assert/strict'),fs=require('node:fs');
const {chromium}=require('playwright');
(async()=>{
 const browser=await chromium.launch({executablePath:process.env.CHROME_PATH||'C:/Program Files/Google/Chrome/Application/chrome.exe',headless:true,args:['--disable-background-networking']});
 const widths=[1366,375,320],errors=[],external=[];
 let total=0,vertices=0,segments=0;
 try{
  const page=await browser.newPage();
  page.setDefaultTimeout(6000);
  page.on('pageerror',e=>errors.push(e.message));
  page.on('requestfailed',r=>errors.push(r.url()));
  await page.route('**/*',r=>{if(r.request().url().startsWith('file:'))return r.continue();external.push(r.request().url());return r.abort()});
  await page.goto(pathToFileURL(path.join(__dirname,'index.html')).href);
  const fixture={
    late:['2','无界','101'],knife:['1','1','1/4'],biased:['5/2','3','9/4'],
    cross:['11/3','无界','14/3'],base:['23/2','无界','0'],weak:['1','无界','2'],exact:['0','0','所有半径']
  };
  for(const width of widths){
   await page.setViewportSize({width,height:900});
   for(const [id,a] of Object.entries(fixture)){
    await page.click('[data-key="'+id+'"]');
    assert.equal(await page.innerText('#loss'),a[0],id);
    assert.equal(await page.innerText('#global'),a[1],id);
    assert.ok((await page.innerText('#range')).includes(a[2]),id);
    assert.deepEqual(JSON.parse(await page.textContent('#params')),JSON.parse(fs.readFileSync(path.join(__dirname,'examples',id+'.json'))));
    await page.fill('#radius','3/7');await page.fill('#tol','1/2');
    assert.ok(await page.isVisible('#chart circle'));
    await page.fill('#radius','-2');
    assert.equal(await page.innerText('#loss'),'—');
    await page.fill('#tol','0/0');
    assert.ok((await page.innerText('#range')).includes('分母不能为零'));
    await page.fill('#radius','1.25');await page.fill('#tol','100');
    assert.equal(await page.evaluate(()=>document.documentElement.scrollWidth),width);
    const r=await page.evaluate(()=>{
      const val=x=>String(x).split('/').map(Number).reduce((a,b)=>a/b);
      const select=id=>document.getElementById(id);
      const field=select('radius');
      let checked=0;
      for(const c of d.curve){
        for(const v of [c.start,c.stop??'500']){
          field.value=v;field.dispatchEvent(new Event('input'));
          const real=val(select('loss').textContent);
          const exp=val(v)*val(c.slope)+val(c.intercept);
          if(Math.abs(real-exp)>1e-8)throw Error('bad value: '+v);
          checked++;
        }
      }
      return {segments:d.curve.length,points:checked}
    });
    vertices+=r.points;segments+=r.segments;
    total++;
   }
  }
  if(process.argv.includes('--preview')){
    await page.setViewportSize({width:1260,height:920});await page.click('[data-key=cross]');
    await page.screenshot({path:path.join(__dirname,'dev/preview.png')});
    await page.setViewportSize({width:375,height:860});await page.click('[data-key=late]');
    await page.screenshot({path:path.join(__dirname,'dev/mobile.png')});
  }
 }finally{await browser.close()}
 assert.deepEqual(errors,[]);assert.deepEqual(external,[]);
 console.log(JSON.stringify({widths,total,segments,vertices,errors,external},null,2));
})().catch(e=>{console.error(e);process.exitCode=1})
