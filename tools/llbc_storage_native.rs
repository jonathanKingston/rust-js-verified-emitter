include!("llbc_storage_fixture.rs");
use std::io::{self,BufRead};
use std::panic::{catch_unwind,AssertUnwindSafe};
fn main(){
    std::panic::set_hook(Box::new(|_|{}));
    for line in io::stdin().lock().lines(){let line=line.unwrap();let fields:Vec<_>=line.split_whitespace().collect();let name=fields[0];let first:u32=fields[1].parse().unwrap();let second:u32=fields[2].parse().unwrap();let enabled:bool=fields[3].parse().unwrap();let amount:u32=fields[4].parse().unwrap();
        if name=="state_before"||name=="state_after" {
            let mut value=Flat {first,second,enabled};
            let outcome=catch_unwind(AssertUnwindSafe(||if name=="state_before"{write_before(&mut value,amount)}else{write_after(&mut value,amount)}));
            println!("{{\"outcome\":\"{}\",\"first\":{},\"second\":{},\"enabled\":{}}}",if outcome.is_ok(){"ok"}else{"panic"},value.first,value.second,value.enabled);
        } else {
            let result=catch_unwind(|| match name {
                "shared_then_mutate"=>{let v=shared_then_mutate(first,enabled);format!("{{\"before\":{},\"after\":{},\"enabled\":{}}}",v.before,v.after,v.enabled)},
                "methods"=>{let v=methods(first,amount,enabled);format!("{{\"before\":{},\"after\":{},\"enabled\":{}}}",v.before,v.after,v.enabled)},
                "repeated"=>{let v=repeated(first,enabled);format!("{{\"before\":{},\"after\":{},\"enabled\":{}}}",v.before,v.after,v.enabled)},
                "ordered_before"=>ordered_before(first,second,amount).to_string(),
                "ordered_after"=>ordered_after(first,second,amount).to_string(),
                _=>panic!("unknown native case"),
            });
            println!("{}",result.unwrap_or_else(|_|"panic".to_string()));
        }
    }
}
