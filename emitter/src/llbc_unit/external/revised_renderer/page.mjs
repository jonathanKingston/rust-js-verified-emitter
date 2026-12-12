// Run both renderers in the same browser against the actual, unmodified
// checked boundary and Web IDL dispatch. Each scope owns its own DOM handles.
import {start} from "./dom-checked.mjs";
import {install, render} from "./reference.mjs";
import {render_fixture as compiled} from "./render.mjs";

function check(value,reason) {
    if (!value) throw Error(reason);
}

function scenario(run, failure) {
    const app = document.querySelector("#app");
    app.replaceChildren();
    const trace = [], history = [];
    const originalScroll = Element.prototype.scrollIntoView;
    const originalFocus = HTMLElement.prototype.focus;
    const unusual = new RangeError("thrown");
    const rows = () => [...app.querySelectorAll(".todo-list > li")];
    const task = (id, done = false) => ({id,done,title:"<em>" + id + " 🦀 & \"e\u0301"});
    const first = [task(2), task(4,true), task(7)];
    const second = [task(1), task(4,true), task(6), task(8)];
    let outcome = "success";
    Element.prototype.scrollIntoView = function(options) {
        trace.push(["scroll",this.closest("li").dataset.id,options]);
        check(document.activeElement === this, "scroll before focus");
        return originalScroll.call(this,options);
    };
    HTMLElement.prototype.focus = function(...args) {
        trace.push(["focus",this.closest("li").dataset.id]);
        if (failure === "dom") throw new DOMException("focus", "InvalidStateError");
        if (failure === "throw") throw unusual;
        return originalFocus.apply(this,args);
    };
    function draw(tasks,filter,id) {
        const before = new Map(rows().map(el => [el.dataset.id,el]));
        const editing = id === null ? null : {value:id};
        run({model:{tasks,next_id:10,filter},editing,listeners:[]});
        const selected = tasks.filter(t => !filter || (filter === 2) === t.done);
        const current = rows();
        check(current.length === selected.length,"row count");
        const actual = current.map((el,i) => {
            const t = selected[i];
            check(+el.dataset.id === t.id, "row order");
            if (before.has(el.dataset.id)) check(el === before.get(el.dataset.id), "replaced surviving row");
            const toggle = el.querySelector(".toggle"), edit = el.querySelector(".edit");
            check(toggle.checked === t.done && toggle.getAttribute("aria-label") === t.title, "toggle");
            check(el.querySelector("label").textContent === t.title,"label");
            if (t.id === id) check(document.activeElement === edit && edit.value === t.title, "editing");
            return [el.dataset.id,el.className,toggle.checked,edit.value];
        });
        check(app.querySelectorAll("a.selected[aria-current=page]").length === 1, "selected filter");
        history.push([actual,app.innerHTML,app.querySelector(".toggle-all").checked]);
    }
    try {
        const stop=start(() => {
            install();
            draw(first,0,null);
            draw(second,0,4);
            draw(second,1,4);
            draw(second,2,4);
            draw([],0,null);
        },()=>{});
        stop();
    } catch (error) {
        if (failure === "throw" && error === unusual) outcome = "original";
        else if (failure === "dom" && error.constructor === Error && error.message === "Rust panic") outcome = "panic";
        else throw error;
    } finally {
        Element.prototype.scrollIntoView = originalScroll;
        HTMLElement.prototype.focus = originalFocus;
    }
    check(outcome === ({none:"success",dom:"panic",throw:"original"})[failure],"failure mode");
    const pair = [["focus","4"],["scroll","4",{block:"nearest"}]];
    const expected = failure === "none" ? [...pair,...pair] : [pair[0]];
    check(JSON.stringify(trace) === JSON.stringify(expected),"focus/scroll sequence " + JSON.stringify(trace));
    return JSON.stringify({history,trace,outcome,html:app.innerHTML});
}

try {
    for (const mode of ["none","dom","throw"]) {
        check(scenario(compiled,mode) === scenario(app => render(app.model,app.editing),mode),mode);
    }
    document.body.textContent="RENDER_PASS";
} catch (error) {
    document.body.textContent="RENDER_FAIL " + error.stack;
}
