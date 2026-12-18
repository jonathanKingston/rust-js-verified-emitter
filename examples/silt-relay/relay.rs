// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(all(target_arch = "wasm32", not(feature = "linked-render")), no_std)]
#[cfg(all(target_arch = "wasm32", not(feature = "linked-render")))]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! { core::arch::wasm32::unreachable() }

#[cfg(target_arch = "wasm32")]
mod wasm_abi;

#[cfg(all(target_arch = "wasm32", feature = "linked-render"))]
#[path = "render/render_frame.rs"]
mod render_frame;

const PLAYER_RADIUS:f32 = 0.17;
const CABINET_CLEARANCE:f32 = 0.26;
const CHASE: u32 = 0;
const MELEE: u32 = 1;
const THROW: u32 = 2;
const STAGGERED: u32 = 3;
const GRID: usize = 17 * 15;

#[derive(Clone,Copy)]
struct Algae { x:f32,y:f32,dx:f32,dy:f32,left:f32 }
impl Algae {
 const fn empty()->Self { Self{x:0.0,y:0.0,dx:0.0,dy:0.0,left:0.0} }
 fn advance(&mut self, px:f32,py:f32,dt:f32)->bool {
   let mut left=dt.min(self.left);
   while left>0.0 {
     let d=left.min(0.016);
     left-=d;self.left-=d;
     let next=(self.x+self.dx*d,self.y+self.dy*d);
     if !line_clear(self.x,self.y,next.0,next.1){self.left=0.0;return false;}
     (self.x,self.y)=next;
     if dsq(self.x,self.y,px,py)<0.24*0.24 && line_clear(self.x,self.y,px,py){
       self.left=0.0;
       return !raised_at(px as i32,py as i32);
     }
   }
   false
 }
}
// No coordinates are consulted when `present` is false. Keep the same f32
// calculations and represent optional pairs without an aggregate enum.
#[derive(Clone,Copy)]
struct MaybePoint { present:bool,x:f32,y:f32 }
impl MaybePoint {
 const fn absent()->Self { Self{present:false,x:0.0,y:0.0} }
 fn at(x:f32,y:f32)->Self { Self{present:true,x,y} }
}
#[derive(Clone,Copy)]
struct Creature {
 active:bool,x:f32,y:f32,state:u32,timer:f32,cooldown:f32,aim_x:f32,aim_y:f32,
 waypoint:MaybePoint, route_in:f32,
}
impl Creature {
 const fn empty()->Self {
   Self{active:false,x:0.0,y:0.0,state:CHASE,timer:0.0,cooldown:0.0,
        aim_x:0.0,aim_y:0.0,waypoint:MaybePoint::absent(),route_in:0.0}
 }
 fn spawn(&mut self, px:f32,py:f32) {
   if dsq(px,py,11.5,13.5)>=36.0 {
     self.x=11.5; self.y=13.5;
   } else {
     self.x=15.5; self.y=5.5;
   }
   self.active=true;
   self.cooldown=1.1;
 }
 fn advance(&mut self, px:f32,py:f32,dt:f32,algae:&mut Algae)->u32 {
   self.cooldown=(self.cooldown-dt).max(0.0);
   let distance=dsq(self.x,self.y,px,py);
   let exposed=!raised_at(px as i32,py as i32);
   let visible=distance<21.16 && line_clear(self.x,self.y,px,py);
   if self.state!=CHASE {
     self.timer-=dt;
     if self.timer>0.0 {return 0;}
     let state=self.state;
     self.state=CHASE;
     match state {
       MELEE=>{
         self.cooldown=1.7;
         return u32::from(exposed && distance<=0.95*0.95 && visible);
       }
       THROW=>{
         self.cooldown=2.4;
         let direction=unit(self.aim_x-self.x,self.aim_y-self.y);
         if direction.present {
           *algae=Algae{x:self.x,y:self.y,dx:direction.x*3.9,dy:direction.y*3.9,left:1.25};
         }
         return 0;
       }
       _=>{}
     }
   }
   if exposed && visible && self.cooldown==0.0 {
     if distance<0.88*0.88 {
       self.state=MELEE;
       self.timer=0.46;
       return 0;
     }
     if distance>=1.42*1.42 && algae.left<=0.0 {
       self.state=THROW;
       self.timer=0.62;
       self.aim_x=px;self.aim_y=py;
       return 0;
     }
   }
   if exposed && visible && distance>0.60*0.60 && path_clear(self.x,self.y,px,py,true) {
     self.move_toward(px,py,dt);
     self.waypoint=MaybePoint::absent();
     self.route_in=0.0;
   } else if !exposed || distance>0.60*0.60 {
     self.route_in=(self.route_in-dt).max(0.0);
     if self.waypoint.present &&
       dsq(self.x,self.y,self.waypoint.x,self.waypoint.y)<0.045*0.045 {
       self.waypoint=MaybePoint::absent();
       self.route_in=0.0;
     }
     if !self.waypoint.present && self.route_in==0.0 {
       self.waypoint=next_waypoint(self.x,self.y,px,py);
       self.route_in=0.35;
     }
     if self.waypoint.present { self.move_toward(self.waypoint.x,self.waypoint.y,dt); }
   }
   0
 }
 fn move_toward(&mut self,x:f32,y:f32,dt:f32) {
   let ox=x-self.x;let oy=y-self.y;
   let direction=unit(ox,oy);
   if direction.present {
     let d=(dt*1.12).min(magnitude(ox,oy));
     let nx=self.x+direction.x*d;let ny=self.y+direction.y*d;
     if clear(nx,ny) {(self.x,self.y)=(nx,ny);}
   }
 }
}
fn dsq(x:f32,y:f32,tx:f32,ty:f32)->f32 { (tx-x)*(tx-x)+(ty-y)*(ty-y) }
fn magnitude(x:f32,y:f32)->f32 {
 let a=x.abs().max(y.abs());
 if a==0.0{return 0.0;}
 let b=x.abs().min(y.abs())/a;
 let sq=1.0+b*b;
 let mut z=1.0;
 let mut i=0u32;
 while i<4 {z=(z+sq/z)*0.5;i+=1;}
 a*z
}
fn unit(x:f32,y:f32)->MaybePoint {
 let d=magnitude(x,y);
 if d>0.0001 && d.is_finite() { MaybePoint::at(x/d,y/d) } else { MaybePoint::absent() }
}
fn creature_clear(x:f32,y:f32)->bool {
 clear(x,y)&&!raised_at(x as i32,y as i32)
}
fn blocked_ray(x:f32,y:f32)->bool {
 if tile_at(x as i32,y as i32)==b'#' {return true;}
 let mut i=0;
 while i<4 {
   let h=cabinet_half(i)+0.04;
   if (x-cabinet_x(i)).abs()<=h && (y-cabinet_y(i)).abs()<=h {return true;}
   i+=1;
 }
 false
}
fn line_clear(x:f32,y:f32,tx:f32,ty:f32)->bool {
 let count=((tx-x).abs().max((ty-y).abs())/0.035) as u32+1;
 let mut i=1;
 while i<=count {
   let f=i as f32/count as f32;
   if blocked_ray(x+(tx-x)*f,y+(ty-y)*f) {return false;}
   if i==count {break;}
   i+=1;
 }
 true
}
fn path_clear(x:f32,y:f32,tx:f32,ty:f32,wet_only:bool)->bool {
 let count=((tx-x).abs().max((ty-y).abs())/0.12) as u32+1;
 let mut i=1;
 while i<=count {
   let f=i as f32/count as f32;
   let a=x+(tx-x)*f;let b=y+(ty-y)*f;
   let valid=if wet_only {creature_clear(a,b)} else {clear(a,b)};
   if !valid {return false;}
   if i==count {break;}
   i+=1;
 }
 true
}
fn center(cell:usize)->(f32,f32) { ((cell%17) as f32+0.5,(cell/17) as f32+0.5) }
fn next_waypoint(x:f32,y:f32,px:f32,py:f32)->MaybePoint {
 // Search navigable cells, allowing transit over dry passages. Pick the wet cell closest to the player
 // so a raised platform or standing next to a cabinet never invalidates the route.
 let start=y as usize*17+x as usize;
 let mut queue=[0u8;GRID];
 let mut first=[u8::MAX;GRID];
 queue[0]=start as u8;first[start]=start as u8;
 let mut cursor=0;let mut end=1;
 let mut best=start;let mut best_d=dsq(x,y,px,py);
 while cursor<end {
   let cell=queue[cursor] as usize;
   cursor+=1;
   let (cx,cy)=center(cell);
   let distance=dsq(cx,cy,px,py);
   if cell!=start && creature_clear(cx,cy) && distance<best_d {best=cell;best_d=distance;}
   // The outer rows and columns are walls and are never enqueued.
   for n in [cell-1,cell+1,cell-17,cell+17] {
     if first[n]!=u8::MAX {continue;}
     let (nx,ny)=center(n);
     if !clear(nx,ny) {continue;}
     first[n]=if cell==start { n as u8 } else { first[cell] };
     queue[end]=n as u8;end+=1;
   }
 }
 if best==start{return MaybePoint::absent();}
 let next=center(first[best] as usize);
 // Align to the current cell center before a turn; do not clip corners.
 let (wx,wy)=if path_clear(x,y,next.0,next.1,false) {next} else {center(start)};
 MaybePoint::at(wx,wy)
}

#[derive(Clone,Copy)]
pub struct Run { x:f32,y:f32,mask:u32,seconds:f32,air:f32,done:bool,failed:bool, repaired:u32,wrench_in:f32,
 creature:Creature,algae:Algae,hits:u32,hit_kind:u32 }
impl Run {
 pub const fn start()->Self { Self{x:3.5,y:4.35,mask:0,seconds:0.0,air:1.0,done:false,failed:false,repaired:0,wrench_in:0.0,
 creature:Creature::empty(),algae:Algae::empty(),hits:0,hit_kind:0} }
 pub fn walk(&mut self, dx:f32,dy:f32,dt:f32) {
   if self.done || self.failed || !dt.is_finite() || dt<0.0 || dt>0.12 {return;}
   if dt==0.0{return;}
   self.seconds+=dt;
   self.wrench_in=(self.wrench_in-dt).max(0.0);
   let flood = flood_at(self.seconds);
   let current_depth = water_depth(flood, self.x as i32, self.y as i32);
   if dx.is_finite() && dy.is_finite() {
     let speed = 2.6 * (1.0 - current_depth * 0.42);
     let nx = self.x + dx.clamp(-1.0, 1.0) * dt * speed;
     let ny = self.y + dy.clamp(-1.0, 1.0) * dt * speed;
     if clear(nx, self.y) { self.x = nx; }
     if clear(self.x, ny) { self.y = ny; }
   }
   let depth = water_depth(flood, self.x as i32, self.y as i32);
   if depth >= 0.62 {
     self.air = (self.air - dt / 32.0).max(0.0);
     self.failed = self.air == 0.0;
   } else {
     self.air = (self.air + dt / 10.0).min(1.0);
   }
   if flood == 1.0 && !self.failed {
     if !self.creature.active { self.creature.spawn(self.x,self.y); }
     let hit=self.algae.advance(self.x,self.y,dt);
     let melee=self.creature.advance(self.x,self.y,dt,&mut self.algae);
     if hit || melee!=0 {
       self.hits+=1;
       self.hit_kind=if hit {2} else {1};
       self.air=(self.air-if hit {0.075} else {0.12}).max(0.0);
       self.failed=self.air==0.0;
     }
   }
 }
 pub fn wrench(&mut self,dx:f32,dy:f32)->u32 {
   if self.done || self.failed {return 0;}
   let id=self.nearby();
   if id>=1 && id<=3 {
     let bit=1<<(id-1);
     if self.repaired&bit==0 {
       self.repaired|=bit;
       return 1;
     }
   }
   if !dx.is_finite() || !dy.is_finite() {return 0;}
   if self.wrench_in>0.0 {return 3;}
   self.wrench_in=0.32;
   if !self.creature.active {return 0;}
   let cx=self.creature.x;let cy=self.creature.y;
   if dsq(self.x,self.y,cx,cy)>1.28*1.28 || !line_clear(self.x,self.y,cx,cy) {return 0;}
   let facing=unit(dx,dy);
   let target=unit(cx-self.x,cy-self.y);
   if facing.present && target.present {
     if facing.x*target.x+facing.y*target.y>=0.67 {
       self.creature.state=STAGGERED;
       self.creature.timer=1.05;
       self.creature.cooldown=1.6;
       self.wrench_in=1.15; // Prevent locking the creature in stagger.
       return 2;
     }
   }
   0
 }
 pub fn nearby(&self)->u32 {
   let mut i=0;
   while i<4 {
     let dx=self.x-cabinet_x(i);let dy=self.y-cabinet_y(i);
     if dx*dx+dy*dy<0.83 {return i+1;}
     i+=1;
   }
   0
 }
 pub fn interact(&mut self, id:u32, aligned:bool)->i32 {
   if self.done || self.failed || self.nearby()!=id {return 0;}
   match id {
    1..=3 => {
     let bit=1<<(id-1);
     if self.mask&bit!=0{return 0;}
     if self.repaired&bit==0{return -3;}
     if !aligned{return -1;}
     self.mask|=bit;1
    }
    4 if self.mask==7 => { self.done=true;2 }
    4 => -2,
    _=>0,
   }
 }
}
// The simulation owns no global state. Each caller keeps its own Run.
impl Run {
    pub fn camera_x(&self) -> f32 { self.x }
    pub fn camera_y(&self) -> f32 { self.y }
    pub fn relays(&self) -> u32 { self.mask }
    pub fn elapsed(&self) -> f32 { self.seconds }
    pub fn flood(&self) -> f32 { flood_at(self.seconds) }
    pub fn depth(&self, x: i32, y: i32) -> f32 { water_depth(self.flood(), x, y) }
    pub fn air(&self) -> f32 { self.air }
    pub fn failed(&self) -> u32 { self.failed as u32 }
    pub fn creature_active(&self) -> u32 { self.creature.active as u32 }
    pub fn creature_x(&self) -> f32 { self.creature.x }
    pub fn creature_y(&self) -> f32 { self.creature.y }
    pub fn creature_state(&self) -> u32 { self.creature.state }
    pub fn algae_active(&self) -> u32 { (self.algae.left > 0.0) as u32 }
    pub fn algae_x(&self) -> f32 { self.algae.x }
    pub fn algae_y(&self) -> f32 { self.algae.y }
    pub fn creature_hits(&self) -> u32 { self.hits }
    pub fn creature_hit_kind(&self) -> u32 { self.hit_kind }
    pub fn repaired(&self) -> u32 { self.repaired }
}
pub fn tile(x: i32, y: i32) -> u32 { tile_at(x, y) as u32 }
pub fn raised(x: i32, y: i32) -> u32 { raised_at(x, y) as u32 }
pub fn cabinet_x(i: u32) -> f32 { match i { 0=>2.5, 1=>6.5, 2=>14.5, 3=>15.5, _=>0.0 } }
pub fn cabinet_y(i: u32) -> f32 { match i { 0=>2.5, 1=>8.5, 2=>10.5, 3=>2.5, _=>0.0 } }
pub fn cabinet_half(i: u32) -> f32 { if i<=2 {0.27} else if i==3 {0.34} else {0.0} }

fn tile_at(x:i32,y:i32)->u8 {
    if x<0||y<0||x>=17||y>=15 {return b'#';}
    // Least-significant bit is the left wall; a set bit marks a wall.
    let wall_mask:u32=match y {
        0 => 0x1ffff,
        1 => 0x10041,
        2 => 0x10e41,
        3 => 0x10a41,
        4 => 0x10a01,
        5 => 0x13bf7,
        6 => 0x10101,
        7 => 0x13939,
        8 => 0x10909,
        9 => 0x10909,
        10 => 0x10939,
        11 => 0x12001,
        12 => 0x123f7,
        13 => 0x12001,
        14 => 0x1ffff,
        _ => return b'#',
    };
    if (wall_mask & (1_u32 << x as u32))!=0 {return b'#';}
    if x==2 && y==2 { return b'a'; }
    if x==15 && y==2 { return b'E'; }
    if x==6 && y==8 { return b'b'; }
    if x==14 && y==10 { return b'c'; }
    b'.'
}
fn flood_at(seconds: f32) -> f32 {
    ((seconds - 90.0) / 75.0).clamp(0.0, 1.0)
}
fn raised_at(x: i32, y: i32) -> bool {
    // Platforms around the consoles and lift, plus marked refuges in the halls.
    matches!((x, y),
        (2, 2) | (3, 2) | (3, 4) | (7, 4) |
        (4, 6) | (6, 8) | (7, 8) | (6, 11) | (10, 11) |
        (14, 10) | (15, 10) | (14, 7) | (14, 2) | (15, 2))
}
fn water_depth(flood: f32, x: i32, y: i32) -> f32 {
    if tile_at(x, y) == b'#' || raised_at(x, y) { return 0.0; }
    let floor = if y >= 9 { 0.0 } else if y >= 5 { 0.18 } else { 0.36 };
    (flood - floor).max(0.0)
}
fn clear(x:f32,y:f32)->bool {
    let r=PLAYER_RADIUS;
    if tile_at((x-r) as i32,(y-r) as i32)==b'#'
       || tile_at((x+r) as i32,(y-r) as i32)==b'#'
       || tile_at((x-r) as i32,(y+r) as i32)==b'#'
       || tile_at((x+r) as i32,(y+r) as i32)==b'#' {return false;}
    let mut i=0;
    while i<4 {
      let h=cabinet_half(i)+CABINET_CLEARANCE;
      if !((x-cabinet_x(i)).abs()>=h || (y-cabinet_y(i)).abs()>=h) {return false;}
      i+=1;
    }
    true
}

#[cfg(test)]
mod test{
 use super::*;
 #[test]fn cabinets_stop_walk_without_blocking_tuning(){
   for i in 0..4 {
     let (cx,cy,h)=(cabinet_x(i),cabinet_y(i),cabinet_half(i));
     assert!(!clear(cx,cy));
     let mut approaches=0;
     for (dx,dy) in [(1.0,0.0),(-1.0,0.0),(0.0,1.0),(0.0,-1.0)]{
       let mut r=Run::start();
       r.x=cx+dx*0.78;r.y=cy+dy*0.78;r.mask=if i==3 {7} else {0};
       if !clear(r.x,r.y){continue;}
       approaches+=1;
       for _ in 0..30 {r.walk(-dx,-dy,0.04);}
       let distance=(r.x-cx).abs()+(r.y-cy).abs();
       assert!(distance>=h+CABINET_CLEARANCE-0.0001 && distance<h+CABINET_CLEARANCE+0.11);
       assert_eq!(r.nearby(),(i+1) as u32);
       if i<3 {assert_eq!(r.wrench(0.0,0.0),1);}
       assert_eq!(r.interact((i+1) as u32,true), if i==3 {2} else {1});
     }
     assert!(approaches>=2);
   }
 }
 #[test]fn geometry_reaches_every_objective(){
   let mut done=std::collections::HashSet::new();let mut queue=std::collections::VecDeque::from([(2,13)]);
   while let Some((x,y))=queue.pop_front(){if tile_at(x,y)==b'#'||!done.insert((x,y)){continue}
      queue.extend([(x+1,y),(x-1,y),(x,y+1),(x,y-1)]);}
   for p in [(2,2),(6,8),(14,10),(15,2)]{assert!(done.contains(&p),"{p:?}");}
 }
 #[test]fn rejects_remote_and_missed_tune_and_requires_all_relays(){
   let mut r=Run::start(); assert_eq!(r.interact(1,true),0);
   r.x=15.5;r.y=2.5;assert_eq!(r.interact(4,true),-2);
   for (id,x,y) in [(1,2.5,2.5),(2,6.5,8.5),(3,14.5,10.5)] {
    r.x=x;r.y=y;assert_eq!(r.interact(id,false),-3);assert_eq!(r.wrench(0.0,0.0),1);assert_eq!(r.interact(id,false),-1);assert_eq!(r.interact(id,true),1);
    assert_eq!(r.interact(id,true),0);
   }
   r.x=15.5;r.y=2.5; assert_eq!(r.interact(4,true),2);assert!(r.done);
   let time=r.seconds;r.walk(1.0,1.0,0.1);assert_eq!(r.seconds,time);
 }
 #[test]fn stops_at_wall_and_rejects_bad_delta(){let mut r=Run::start();
    for _ in 0..60 {r.walk(-1.0,0.0,0.1);}assert!((1.1..1.5).contains(&r.x));
    let x=r.x; r.walk(1.0,0.0,f32::NAN);assert_eq!(r.x,x);
 }
 #[test] fn flood_ramps_unevenly_after_grace(){
    let mut r=Run::start(); r.x=11.5; r.y=11.5;
    for _ in 0..890 { r.walk(0.0,0.0,0.1); }
    assert_eq!(flood_at(r.seconds),0.0);
    assert_eq!(r.air,1.0);
    for _ in 0..110 { r.walk(0.0,0.0,0.1); }
    let f=flood_at(r.seconds);
    assert!((0.12..0.15).contains(&f));
    assert_eq!(water_depth(f,11,11),f);
    assert_eq!(water_depth(f,11,2),0.0);
    assert_eq!(water_depth(1.0,6,8),0.0);
    assert_eq!(water_depth(1.0,0,0),0.0);
 }
 #[test] fn deep_water_slows_drains_and_recovers_then_fails(){
    let mut r=Run::start(); r.x=11.5; r.y=11.5; r.seconds=165.0;
    let mut dry = r; dry.seconds=0.0;
    r.walk(1.0,0.0,0.1); dry.walk(1.0,0.0,0.1);
    assert!(r.x<dry.x);
    r.creature.cooldown=120.0; // Isolate flood drain from encounter damage.
    for _ in 0..120 { r.walk(0.0,0.0,0.1); }
    assert!((0.60..0.65).contains(&r.air));
    r.x=10.5; r.y=11.5;
    for _ in 0..45 { r.walk(0.0,0.0,0.1); }
    assert_eq!(r.air,1.0);
    r.x=11.5;
    for _ in 0..321 { r.walk(0.0,0.0,0.1); }
    assert!(r.failed);
    let time=r.seconds; r.walk(-1.0,0.0,0.1); assert_eq!(time,r.seconds);
    assert_eq!(r.interact(4,true),0);
    r=Run::start(); assert_eq!(r.air,1.0); assert_eq!(r.seconds,0.0); assert!(!r.failed);
 }
 #[test] fn can_win_when_flooded(){
    let mut r=Run::start(); r.seconds=200.0;
    for (id,x,y) in [(1,2.5,2.5),(2,6.5,8.5),(3,14.5,10.5),(4,15.5,2.5)] {
       r.x=x; r.y=y; r.walk(0.0,0.0,0.1);
       if id<4 {assert_eq!(r.wrench(0.0,0.0),1);}
       assert_eq!(r.interact(id,true), if id==4 {2} else {1});
    }
    assert!(r.done); assert!(!r.failed); assert_eq!(r.air,1.0);
 }

 #[test] fn creature_appears_only_at_full_water_and_spawns_distant(){
    let mut r=Run::start();r.seconds=164.75;
    r.walk(0.0,0.0,0.12);assert!(!r.creature.active);
    r.walk(0.0,0.0,0.12);assert!(!r.creature.active);
    r.walk(0.0,0.0,0.12);assert!(r.creature.active);
    assert!(dsq(r.x,r.y,r.creature.x,r.creature.y)>=36.0);
    let mut other=Creature::empty();other.spawn(11.5,13.5);
    assert_eq!((other.x,other.y),(15.5,5.5));
 }
 fn encounter(x:f32,y:f32,cx:f32,cy:f32)->Run {
    let mut r=Run::start();r.seconds=165.0;
    (r.x,r.y)=(x,y);
    r.creature.active=true;(r.creature.x,r.creature.y)=(cx,cy);
    r
 }
 #[test] fn melee_telegraphs_and_wrench_needs_range_and_facing(){
    let mut r=encounter(5.5,13.5,6.15,13.5);
    r.walk(0.0,0.0,0.1);assert_eq!(r.creature.state,MELEE);
    assert_eq!(r.hits,0);
    assert_eq!(r.wrench(-1.0,0.0),0);
    assert_eq!(r.wrench(1.0,0.0),3);
    for _ in 0..4 {r.walk(0.0,0.0,0.1);}
    assert_eq!(r.wrench(1.0,0.0),2);
    for _ in 0..9 {r.walk(0.0,0.0,0.1);}
    assert_eq!(r.hits,0);
    assert_eq!(r.creature.state,STAGGERED);
    assert_eq!(r.wrench(1.0,0.0),3);
    let mut hit=encounter(5.5,13.5,6.15,13.5);
    for _ in 0..6 {hit.walk(0.0,0.0,0.1);}
    assert_eq!(hit.hits,1);assert_eq!(hit.hit_kind,1);
    assert!(hit.air>0.82 && hit.air<0.9);
 }
 #[test] fn ranged_aim_locks_before_launch_and_algae_stops_at_walls(){
    let mut direct=encounter(6.5,13.5,3.5,13.5);
    direct.walk(0.0,0.0,0.1);assert_eq!(direct.creature.state,THROW);
    assert_eq!(direct.algae.left,0.0);
    let mut dodged=direct; dodged.x=7.6;
    for _ in 0..10 {dodged.walk(1.0,0.0,0.1);}
    assert_eq!(dodged.hits,0);
    for _ in 0..15 {direct.walk(0.0,0.0,0.1);}
    assert_eq!(direct.hits,1);assert_eq!(direct.hit_kind,2);
    let mut wall=Algae{x:9.7,y:13.5,dx:0.0,dy:-3.9,left:1.0};
    assert!(!wall.advance(9.7,11.5,1.0));
    assert_eq!(wall.left,0.0);assert!(wall.y>=13.0);
 }
 #[test] fn creature_routes_around_walls_and_leaves_raised_player_safe(){
    let mut r=encounter(3.5,4.5,11.5,13.5);
    let initial=dsq(r.x,r.y,r.creature.x,r.creature.y);
    for _ in 0..650 {
     r.walk(0.0,0.0,0.1);
     assert!(clear(r.creature.x,r.creature.y));
    }
    assert!(dsq(r.x,r.y,r.creature.x,r.creature.y)<initial*0.2,
            "creature at {}, {}",r.creature.x,r.creature.y);
    assert_eq!(r.air,1.0); assert_eq!(r.hits,0);
 }

 #[test]
 fn independent_runs_can_be_interleaved_and_reset() {
   let mut first=Run::start();
   let mut second=Run::start();
   for i in 0..20 {
     first.walk(1.0,0.0,0.01);
     second.walk(0.0,1.0,0.02);
     assert_eq!(first.camera_y().to_bits(),4.35_f32.to_bits());
     if i == 0 { assert_eq!(second.camera_x().to_bits(),3.5_f32.to_bits()); }
   }
   assert!(first.camera_x()>3.5);
   assert!(second.camera_y()>4.35);
   assert!(second.elapsed()>first.elapsed());
   let untouched=(second.camera_x().to_bits(),second.camera_y().to_bits(),second.elapsed().to_bits());
   first=Run::start();
   assert_eq!(first.elapsed().to_bits(),0.0_f32.to_bits());
   assert_eq!((second.camera_x().to_bits(),second.camera_y().to_bits(),second.elapsed().to_bits()),untouched);
 }

 #[test]
 fn optional_direction_preserves_original_threshold_and_float_bits() {
    for x in [-0.0,0.0,0.00001,0.0001,0.0002,-3.0,3.0,f32::MAX,f32::INFINITY,f32::NAN] {
      for y in [-0.0,0.0,0.00001,0.0001,0.0002,-4.0,4.0,f32::MAX,f32::NEG_INFINITY,f32::NAN] {
        let d=magnitude(x,y);
        let old=(d>0.0001 && d.is_finite()).then(||(x/d,y/d));
        let point=unit(x,y);
        assert_eq!(point.present,old.is_some());
        if let Some((ox,oy))=old {
          if ox.is_nan() {assert!(point.x.is_nan());} else {assert_eq!(point.x.to_bits(),ox.to_bits());}
          if oy.is_nan() {assert!(point.y.is_nan());} else {assert_eq!(point.y.to_bits(),oy.to_bits());}
        }
      }
    }
 }

 #[test]
 fn compressed_tile_query_matches_the_full_preview_map() {
    let original = [
        b"#################",
        b"#.....#.........#",
        b"#.a...#..###...E#",
        b"#.....#..#.#....#",
        b"#........#.#....#",
        b"###.######.###..#",
        b"#.......#.......#",
        b"#..###..#..###..#",
        b"#..#..b.#..#....#",
        b"#..#....#..#....#",
        b"#..###..#..#..c.#",
        b"#............#..#",
        b"###.######...#..#",
        b"#............#..#",
        b"#################",
    ];
    for y in -1..=15 {for x in -1..=17 {
      let expect=if (0..17).contains(&x) && (0..15).contains(&y)
                   {original[y as usize][x as usize]} else {b'#'};
      assert_eq!(tile_at(x,y), expect, "tile {x},{y}");
    }}
    let cabinets=[(2.5,2.5,0.27),(6.5,8.5,0.27),(14.5,10.5,0.27),(15.5,2.5,0.34)];
    for i in [0,1,2,3,4,u32::MAX] {
      let expect=cabinets.get(i as usize).copied().unwrap_or((0.0,0.0,0.0));
      assert_eq!((cabinet_x(i),cabinet_y(i),cabinet_half(i)),expect);
    }
 }

}
