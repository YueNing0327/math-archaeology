/* Browser QA. Requires Node.js and Playwright only for testing, not for using the page.
 * Set CHROME_PATH to a local browser binary if necessary. SPDX-License-Identifier: Apache-2.0.
 */
const { chromium } = require("playwright"), assert = require("node:assert/strict");
const path = require("node:path"), fs = require("node:fs"), {pathToFileURL} = require("node:url");
(async () => {
  const chrome = process.env.CHROME_PATH || "C:\\Program Files\\Google\\Chrome\\Application\\chrome.exe";
  const browser = await chromium.launch({headless:true, executablePath:fs.existsSync(chrome)?chrome:undefined,
                                        args:["--disable-background-networking"]});
  const report={widths:[],errors:[],external:[]};
  try {
    const p = await browser.newPage({acceptDownloads:true});
    p.on("pageerror", e => report.errors.push(e.message));
    await p.route(/^https?:/,r=>{report.external.push(r.request().url());return r.abort();});
    await p.goto(pathToFileURL(path.resolve(__dirname,"triads.html")).href);
    const read=id=>p.locator("#"+id).innerText();
    const seeds=JSON.parse(await p.locator("#seedRecords").textContent());
    const file=fs.readFileSync(path.resolve(__dirname,"seeds19.jsonl"),"utf8").trim().split(/\r?\n/).map(JSON.parse);
    assert.deepEqual(seeds,file);
    report.seeds=seeds.length;
    const run = async d => {
      await p.locator("#loads").fill(d);
      await p.locator(".main").click();
    };
    for(const width of [1366,375,320]) {
      await p.setViewportSize({width,height:1000});
      const buttons=p.locator("#examples button"),values=[];
      for(const [i,g] of [6,5,9,9,0,57].entries()) {
        await buttons.nth(i).click();
        assert.equal(await read("error"),"");
        assert.equal(await p.locator("#results").isVisible(),true);
        const no = i===0||i===2||i===4;
        assert.equal((await read("headline")).includes("排不下"),no);
        assert.equal(await p.locator(".team:visible").count(),g);
        assert.equal(await p.locator("#matrix .hit:visible").count(),6*g);
        if(g>0){
          await p.locator(".team").last().click();
          assert.equal(await p.locator("#matrix .focus").count(),6);
          assert((await read("pairHint")).includes("第 "+g+" 组"));
        }
        const overflow=await p.evaluate(()=>document.documentElement.scrollWidth>innerWidth);
        assert(!overflow);
        values.push(g);
        if(process.env.SNAP_DIR && [0,5].includes(i)) {
          await p.evaluate(()=>window.scrollTo(0,0));
          await p.screenshot({path:path.join(process.env.SNAP_DIR,"triads"+width+"-"+i+".png"),fullPage:true});
        }
      }
      await run("0,0");assert.equal(await p.locator(".team").count(),0);
      await run("0，2，1，1，1");
      assert((await read("repair")).includes("最少补 1"));
      const dl=p.waitForEvent("download");
      await p.locator("#download").click();
      const csv=fs.readFileSync(await (await dl).path(),"utf8");
      assert(csv.includes("补1")&&csv.split("\n").length===3);
      for(const sample of ["-1","9e8","1,,2","1.5","3 ".repeat(20)]){
        await run(sample);assert.notEqual(await read("error"),"");assert(!await p.locator("#results").isVisible());
      }
      report.widths.push({width,groups:values,malformed:5,csv:true});
    }
    if(process.argv.includes("--deep")){
      const stats=await p.evaluate(()=>{
        const result={all:0,yes:0,first:0,later:0,not_divisible:0};
        const d=[];
        function visit(n,lo,total) {
          if(!n) {
            result.all++;
            if(total%3)result.not_divisible++;
            else{
              const a=triads.solve(d);
              if(a.failed) result[a.trace.length===1?"first":"later"]++;
              else result.yes++;
            }
            return;
          }
          for(let i=lo;i>0;i--){
            d.push(i);visit(n-1,i,total+i);d.pop();
          }
        }
        for(let n=3;n<=19;n++) visit(n,Math.floor((n-1)/2),0);
        return result;
      });
      assert.deepEqual(stats,{all:3199739,yes:447430,first:512666,later:106515,not_divisible:2133128});
      report.full=stats;
    }
    assert.deepEqual(report.errors,[]);
    assert.deepEqual(report.external,[]);
    console.log(JSON.stringify(report,null,2));
  }finally{await browser.close();}
})().catch(e=>{console.error(e);process.exitCode=1;});
