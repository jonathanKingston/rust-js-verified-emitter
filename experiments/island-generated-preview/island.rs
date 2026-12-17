include!("host_imports.rs");

fn trail(layer: u32, x: &str, y: &str) {
    let dot = create_circle();
    set_cx(dot, x);
    set_cy(dot, y);
    set_r(dot, "2.4");
    set_fill(dot, "#393735");
    set_opacity(dot, "0.4");
    append(layer, dot);
    release(dot);
}

fn line(layer: u32, points: &str, color: &str, thickness: &str) {
    let path = create_polyline();
    set_points(path, points);
    set_fill(path, "none");
    set_stroke(path, color);
    set_stroke_width(path, thickness);
    set_stroke_linejoin(path, "round");
    set_stroke_linecap(path, "round");
    append(layer, path);
    release(path);
}

fn marker(layer: u32, x: &str, y: &str, label_y: &str, label: &str) {
    let dot = create_circle();
    set_cx(dot, x);
    set_cy(dot, y);
    set_r(dot, "10");
    set_fill(dot, "#242a28");
    set_stroke(dot, "#fbf5e8");
    set_stroke_width(dot, "2");
    append(layer, dot);
    release(dot);

    let text = create_text();
    set_x(text, x);
    set_y(text, label_y);
    set_fill(text, "#fff");
    set_font_size(text, "11");
    set_text_anchor(text, "middle");
    set_text(text, label);
    append(layer, text);
    release(text);
}

mod kernel;

fn digit(n: u32) -> &'static str {
    match n { 0=>"0", 1=>"1", 2=>"2", 3=>"3", 4=>"4", 5=>"5", 6=>"6", 7=>"7", 8=>"8", _=>"9" }
}

fn decimal(n: u32) -> String {
    let mut out = String::from("");
    if n >= 1000 { out.push_str(digit(n / 1000)); }
    if n >= 100 { out.push_str(digit(n / 100 % 10)); }
    if n >= 10 { out.push_str(digit(n / 10 % 10)); }
    out.push_str(digit(n % 10));
    out
}

fn legacy_x(n:u32)->u32 {n % 32 * 20 + 10}
fn legacy_y(n:u32)->u32 {n / 32 * 20 + 10}

mod terrain;

const SEED: u32=0;
const START: u32=1;
const END: u32=2;
const CURSOR: u32=3;
fn material(seed:u32,i:u32)->u32 {
    (terrain::map_word(seed*40+i/16) >> ((i%16)*2)) & 3
}
fn cost(t:u32)->u32 { if t==3 {7} else if t==2 {3} else {t} }
fn color(t:u32)->&'static str { match t {0=>"#b9d2c7",1=>"#e8d9a6",2=>"#a3a66a",_=>"#756e51"} }
fn paint_terrain() {
 let seed=load(SEED); let layer=get_terrain();clear_map(layer);
 let mut i=0;
 while i<640{
  let rect=create_rect();let fill=color(material(seed,i));
  set_x(rect,&decimal(i%32*20));set_y(rect,&decimal(i/32*20));
  set_width(rect,"20");set_height(rect,"20");set_fill(rect,fill);
  set_stroke(rect,fill);set_stroke_width(rect,"0.2");append(layer,rect);release(rect);i+=1;
 }
 release(layer);
}

fn draw() {
    let start=load(START);
    let end=load(END);
    let seed=load(SEED);
    let cursor=load(CURSOR);
    let mut terrain=Vec::new();
    let mut i=0;
    while i<640 { terrain.push(cost(material(seed,i))); i+=1; }
    let route=kernel::solve_owned(&terrain,start,end,if read_strategy(){1}else{0});
    let explored_layer=get_explored();clear_map(explored_layer);
    let mut n=0;
    if read_show() {while n<640 {
        if route[(1+n) as usize]!=0 {trail(explored_layer,&decimal(legacy_x(n)),&decimal(legacy_y(n)));}
        n+=1;
    }}
    let overlay=get_overlay();clear_map(overlay);
    let mut points=String::from("");
    let len=route[0];
    let mut idx=0;
    let mut effort=0;
    while idx<len {
        if idx!=0 {points.push_str(" ");}
        let p=route[(641+idx) as usize];
        if idx+1<len { effort+=terrain[p as usize];}
        points.push_str(&decimal(legacy_x(p)));points.push_str(",");points.push_str(&decimal(legacy_y(p)));
        idx+=1;
    }
    let status=get_status();
    if len!=0 {
        line(overlay,&points,"#f9f0dc","9");line(overlay,&points,"#7e3c55","5");
        let mut message=decimal(len-1);message.push_str(" steps · ");message.push_str(&decimal(effort));message.push_str(" effort");
        set_text(status,&message);
    } else {set_text(status,"No route between these points.");}
    release(status);
    marker(overlay,&decimal(legacy_x(start)),&decimal(legacy_y(start)),&decimal(legacy_y(start)+4),"A");
    marker(overlay,&decimal(legacy_x(end)),&decimal(legacy_y(end)),&decimal(legacy_y(end)+4),"B");
    if cursor<640 {
      let rect=create_rect();
      let x=if cursor%32==0 {String::from("-1")} else {decimal(legacy_x(cursor)-11)};
      let y=if cursor/32==0 {String::from("-1")} else {decimal(legacy_y(cursor)-11)};
      set_x(rect,&x);set_y(rect,&y);set_width(rect,"22");set_height(rect,"22");
      set_fill(rect,"none");set_stroke(rect,"#242a28");set_stroke_width(rect,"2");set_stroke_dasharray(rect,"3 2");
      append(overlay,rect);release(rect);
    }
    release(overlay);release(explored_layer);
}
fn place(i:u32){
    if material(load(SEED),i)==0 {
        let status=get_status(); set_text(status,"Choose a point on land."); release(status);
    } else {
        if read_marker() {save(START,i);} else {save(END,i);}
        draw();
    }
}
fn reset_view(seed:u32){save(SEED,seed);save(START,292);save(END,347);save(CURSOR,640);paint_terrain();draw();}
pub fn next(){reset_view((load(SEED)+1)%16);}
pub fn change_strategy(){draw();}
pub fn change_show(){draw();}
pub fn click_map(ev:u32){
    let xf=32.0*(pointer_x(ev)-rect_left())/rect_width();
    let yf=20.0*(pointer_y(ev)-rect_top())/rect_height();
    if xf>=0.0 && xf<32.0 && yf>=0.0 && yf<20.0 {place(yf as u32*32+xf as u32);}
    release(ev);
}
pub fn key_map(ev:u32){
    let up=key_arrowup(ev);let down=key_arrowdown(ev);let left=key_arrowleft(ev);let right=key_arrowright(ev);
    let place_key=key_enter(ev)||key_space(ev);
    if up||down||left||right||place_key {
      prevent_default(ev);
      let mut cursor=load(CURSOR);
      if cursor==640 { cursor=if read_marker(){load(START)}else{load(END)}; }
      if place_key{save(CURSOR,cursor);place(cursor);}else{
       if up&&cursor>=32 {cursor-=32;}
       if down&&cursor<608 {cursor+=32;}
       if left&&cursor%32!=0 {cursor-=1;}
       if right&&cursor%32!=31 {cursor+=1;}
       save(CURSOR,cursor);draw();
      }
    }
    release(ev);
}
pub fn mount(){
    listen_next();listen_change_strategy();listen_change_show();listen_click_map();listen_key_map();
    reset_view(0);
}
