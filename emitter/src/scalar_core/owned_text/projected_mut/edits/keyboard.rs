//! Original short-circuit selector and key handling for a private caller.
use super::*;
use crate::scalar_core::readonly_host_leaf::{self, Input, Output};

pub(crate) struct Authority<'a> {
    pub(crate) narrow: Option<&'a l::Declaration>,
    pub(crate) handler: &'a l::Declaration,
    pub(crate) matches: &'a l::Declaration,
    pub(crate) key: &'a l::Declaration,
    pub(crate) compare: &'a l::Declaration,
    pub(crate) prevent: &'a l::Declaration,
    pub(crate) finish: &'a l::Declaration,
    pub(crate) app: l::Id,
    pub(crate) event: l::Id,
    pub(crate) editing_field: usize,
    pub(crate) selector: &'a str,
    pub(crate) keys: [&'a str; 2],
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Narrow {
    pub(crate) function: l::Id,
    pub(crate) record: l::Id,
    pub(crate) site: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Witness {
    pub(crate) narrow: Option<Narrow>,
    pub(crate) handler: l::Id,
    pub(crate) editing_field: usize,
    pub(crate) selector: String,
    pub(crate) keys: [String; 2],
    pub(crate) matches: l::Id,
    pub(crate) key_host: l::Id,
    pub(crate) compare_host: l::Id,
    pub(crate) prevent_host: l::Id,
    pub(crate) finish: l::Id,
    pub(crate) presence: u64,
    pub(crate) matched: u64,
    pub(crate) key: u64,
    pub(crate) order: [KeySites; 2],
    pub(crate) release: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct KeySites {
    pub(crate) view: u64,
    pub(crate) compare: u64,
    pub(crate) prevent: u64,
    pub(crate) finish: u64,
}

struct Checked<'a, 'b, 'r> {
    source: &'a l::Source,
    records: &'a RecordContext<'r>,
    auth: Authority<'b>,
    scope: Scope<'b>,
    app: &'b Value,
    app_place: Value,
    event: &'b Value,
    event_place: Value,
    optional: Value,
    compare_host: l::Id,
    prevent_host: l::Id,
}

pub(crate) fn check(
    source: &l::Source,
    records: &RecordContext<'_>,
    auth: Authority<'_>,
) -> Result<Witness> {
    Checked::new(source, records, auth)?.check()
}

impl<'a, 'b, 'r> Checked<'a, 'b, 'r> {
    fn new(
        source: &'a l::Source,
        records: &'a RecordContext<'r>,
        auth: Authority<'b>,
    ) -> Result<Self> {
        let roles = [
            auth.handler,
            auth.matches,
            auth.key,
            auth.compare,
            auth.prevent,
            auth.finish,
        ];
        if auth.app == auth.event
            || auth.keys[0] == auth.keys[1]
            || roles
                .iter()
                .map(|role| role.def_id)
                .collect::<BTreeSet<_>>()
                .len()
                != roles.len()
            || roles.iter().any(|role| {
                !declared(source, role.def_id).is_ok_and(|original| ptr::eq(*role, original))
            })
        {
            return Err(SOURCE.into());
        }
        if let Some(d) = auth.narrow
            && (roles.iter().any(|role| role.def_id == d.def_id)
                || !ptr::eq(declared(source, d.def_id)?, d))
        {
            return Err(SOURCE.into());
        }
        let scope = Scope::new(source, auth.handler, 2)?;
        let app_ref = local_type(scope.slots, 1)?;
        let event_ref = local_type(scope.slots, 2)?;
        let app = reference(app_ref, "Mut", scope.bound)?;
        let event = reference(event_ref, "Shared", scope.bound)?;
        let optional = optional_u32(source)?;
        if record(source, app)?.def_id != auth.app
            || record(source, event)?.def_id != auth.event
            || record_field(source, app, auth.editing_field)? != optional
        {
            return Err(SOURCE.into());
        }
        let formals = [formal(0, app, "Mut"), formal(1, event, "Shared")];
        closed(source, auth.handler, 2, &formals, scope.unit)?;
        closed(
            source,
            auth.finish,
            2,
            &[formals[0].clone(), formals[1].clone(), boolean()],
            scope.unit,
        )?;
        let prevent = readonly_host_leaf::check(source, auth.prevent, records)?;
        if prevent.receiver != auth.event
            || prevent.arguments != [Input::ReceiverField(0)]
            || prevent.result != Output::Unit
            || prevent.static_text_argument.is_some()
        {
            return Err(SOURCE.into());
        }
        let compare_host = host_window::checked_comparison(source, records, auth.compare.def_id)?;
        Ok(Self {
            source,
            records,
            auth,
            scope,
            app,
            app_place: dereference(1, app_ref, app),
            event,
            event_place: dereference(2, event_ref, event),
            optional,
            compare_host,
            prevent_host: prevent.host,
        })
    }

    fn check(&self) -> Result<Witness> {
        let [
            return_live,
            presence_live,
            mention,
            presence,
            confirm,
            guard_live,
            copy_guard,
            guard,
            idle_rows @ ..,
            match_end,
            guard_end,
            presence_end,
            event_end,
            app_end,
            ret,
        ] = rows(self.scope.body)?
        else {
            return Err(SOURCE.into());
        };
        marker(return_live, "StorageLive", 0)?;
        let editing = field(
            &self.app_place,
            None,
            self.auth.editing_field,
            &self.optional,
        );
        if mention["kind"] != json!({"PlaceMention":editing}) {
            return Err(SOURCE.into());
        }
        let (none, some) = option_arms(presence, &editing)?;
        let [set_none] = rows(none)? else {
            return Err(SOURCE.into());
        };
        let [set_some] = rows(some)? else {
            return Err(SOURCE.into());
        };
        let presence_value = use_bool(
            &self.scope,
            set_none,
            &json!({"Const":bool_constant(false)}),
        )?;
        if use_bool(&self.scope, set_some, &json!({"Const":bool_constant(true)}))? != presence_value
        {
            return Err(SOURCE.into());
        }
        self.mark(presence_live, "StorageLive", presence_value)?;
        self.mark(presence_end, "StorageDead", presence_value)?;
        fake_read(confirm, presence_value)?;
        let copy_bool = readonly_host_leaf::copy_bool(self.source)?;
        let tested = use_bool(
            &self.scope,
            copy_guard,
            &json!({"Copy":[presence_value,copy_bool]}),
        )?;
        self.mark(guard_live, "StorageLive", tested)?;
        self.mark(guard_end, "StorageDead", tested)?;
        let (active, idle) = bool_arms(guard, tested)?;
        let none_result = match (self.auth.narrow.is_some(), rows(idle)?, idle_rows) {
            (true, [ret], []) | (false, [], [ret]) => ret,
            _ => return Err(SOURCE.into()),
        };
        self.scope.return_unit(none_result)?;
        for (row, id) in [(event_end, 2), (app_end, 1)] {
            marker(row, "StorageDead", id)?;
        }
        if ret["kind"] != "Return" {
            return Err(SOURCE.into());
        }
        let [
            match_live,
            event_live,
            event_loan,
            selector_live,
            global_live,
            promoted,
            selector,
            call,
            trigger,
        ] = rows(active)?
        else {
            return Err(SOURCE.into());
        };
        let event = self
            .scope
            .shared(event_loan, &self.event_place, self.event)?;
        let (global, label, text) =
            self.scope
                .literal(self.records, promoted, selector, self.auth.selector)?;
        closed(
            self.source,
            self.auth.matches,
            2,
            &[formal(0, self.event, "Shared"), formal(1, text, "Shared")],
            &boolean(),
        )?;
        let matched = self.scope.call(
            call,
            self.auth.matches.def_id,
            2,
            &[moved(event), moved(label)],
            &boolean(),
            &[2, 1],
        )?;
        for (row, place) in [
            (event_live, event),
            (selector_live, label),
            (global_live, global),
            (match_live, matched),
        ] {
            self.mark(row, "StorageLive", place)?;
        }
        self.mark(match_end, "StorageDead", matched)?;
        let (matches, other) = bool_arms(trigger, matched)?;
        let (temps, rest) = split_at(rows(other)?, 3)?;
        self.end_temporaries(temps, &[global, label, event])?;
        match (self.auth.narrow.is_some(), rest) {
            (true, [ret]) => self.scope.return_unit(ret)?,
            (false, []) => {}
            _ => return Err(SOURCE.into()),
        }
        let (witness, mut places) = self.key_flow(
            matches,
            [global, label, event],
            matched,
            tested,
            presence_value,
            text,
        )?;
        places.extend([matched, presence_value, tested, event, global, label]);
        self.scope.distinct(2, &places)?;
        Ok(Witness {
            presence: self.scope.site(presence)?,
            matched: self.scope.site(call)?,
            ..witness
        })
    }

    fn key_flow<'c>(
        &self,
        block: &'c Value,
        selectors: [&Value; 3],
        matched: &Value,
        tested: &Value,
        presence: &Value,
        text: &Value,
    ) -> Result<(Witness, Vec<&'c Value>)> {
        let (selector_retirement, remaining) = split_at(rows(block)?, 3)?;
        self.end_temporaries(selector_retirement, &selectors)?;
        let (read, comparisons) = self
            .read_key(remaining, [matched, tested, presence])
            .map_err(|reason| format!("key receiver: {reason}"))?;
        let KeyRead {
            key,
            host,
            narrow,
            site,
            mut locals,
        } = read;
        let (first, tail) = self.compare(comparisons, key, text, self.auth.keys[0])?;
        let [compared_end, release, key_end, after @ ..] = tail else {
            return Err(SOURCE.into());
        };
        self.mark(compared_end, "StorageDead", first.result)?;
        self.mark(key_end, "StorageDead", key)?;
        if narrow.is_some() {
            if !after.is_empty() {
                return Err(SOURCE.into());
            }
        } else {
            let (dead, ending) = split_at(after, 3)?;
            self.end_temporaries(dead, &[matched, tested, presence])?;
            endings(ending, &[2, 1], "Return")?;
        }
        let enter = self.action(first.yes, &first.close, true)?;
        let escape_prefix = rows(first.no)?;
        let (closes, rest) = split_at(escape_prefix, 4)?;
        self.end_temporaries(closes, &first.close)?;
        let (second, after_second) = self.compare(rest, key, text, self.auth.keys[1])?;
        self.end_temporaries(after_second, &[second.result])?;
        let escape = self.action(second.yes, &second.close, false)?;
        let (retire, fallthrough) = split_at(rows(second.no)?, 4)?;
        self.end_temporaries(retire, &second.close)?;
        let [other] = fallthrough else {
            return Err(SOURCE.into());
        };
        self.scope.return_unit(other)?;
        let calls = [
            first.view,
            first.call,
            enter.prevent,
            enter.finish,
            second.view,
            second.call,
            escape.prevent,
            escape.finish,
        ];
        validate_string_cleanup(
            self.source,
            self.records,
            &self.scope,
            key,
            &calls,
            release,
            &[2, 1],
        )?;
        let keysites = |arm: &Compare<'_>, action: &Action<'_>| -> Result<KeySites> {
            Ok(KeySites {
                view: self.scope.site(arm.view)?,
                compare: self.scope.site(arm.call)?,
                prevent: self.scope.site(action.prevent)?,
                finish: self.scope.site(action.finish)?,
            })
        };
        let order = [keysites(&first, &enter)?, keysites(&second, &escape)?];
        locals.push(key);
        locals.extend(first.locals);
        locals.extend(second.locals);
        locals.extend(enter.locals);
        locals.extend(escape.locals);
        Ok((
            Witness {
                handler: self.auth.handler.def_id,
                editing_field: self.auth.editing_field,
                selector: self.auth.selector.into(),
                keys: self.auth.keys.map(str::to_owned),
                matches: self.auth.matches.def_id,
                key_host: host,
                narrow,
                compare_host: self.compare_host,
                prevent_host: self.prevent_host,
                finish: self.auth.finish.def_id,
                presence: 0,
                matched: 0,
                key: site,
                order,
                release: self.scope.site(release)?,
            },
            locals,
        ))
    }

    // Some browsers can deliver a generic Event on the keyboard listener.
    // On this path only a successful nominal conversion authorizes key().
    // Later prevent_default/finish calls still borrow the original Event.
    fn read_key<'c>(
        &self,
        remaining: &'c [Value],
        guards: [&Value; 3],
    ) -> Result<(KeyRead<'c>, &'c [Value])> {
        let leaf = readonly_host_leaf::check(self.source, self.auth.key, self.records)?;
        if leaf.arguments != [Input::ReceiverField(0)]
            || leaf.result != Output::OwnedString
            || leaf.static_text_argument.is_some()
        {
            return Err(SOURCE.into());
        }
        let (key_live, receiver, get_key, confirm, comparisons, narrow, locals) = if let Some(d) =
            self.auth.narrow
        {
            let [
                key_live,
                option_live,
                event_live,
                loan,
                cast,
                event_end,
                select,
            ] = remaining
            else {
                return Err(SOURCE.into());
            };
            let conversion = readonly_host_leaf::check(self.source, d, self.records)?;
            let Output::OptionalRecord {
                record: nominal, ..
            } = conversion.result
            else {
                return Err(SOURCE.into());
            };
            if conversion.receiver != self.auth.event
                || conversion.arguments != [Input::ReceiverField(0)]
                || conversion.static_text_argument.is_some()
                || nominal != leaf.receiver
                || nominal == self.auth.event
            {
                return Err(SOURCE.into());
            }
            let event = self.scope.shared(loan, &self.event_place, self.event)?;
            let output = &d.signature["output"];
            let ty = &output["Untagged"]["Adt"]["generics"]["types"][0];
            if record(self.source, ty)?.def_id != nominal || &option_of(self.source, ty)? != output
            {
                return Err(SOURCE.into());
            }
            let option = self
                .scope
                .call(cast, d.def_id, 1, &[moved(event)], output, &[2, 1])?;
            self.mark(option_live, "StorageLive", option)?;
            self.mark(event_live, "StorageLive", event)?;
            self.mark(event_end, "StorageDead", event)?;
            let (none, some) = option_arms(select, option)?;
            let [ret, end_option, end_key, dead @ ..] = rows(none)? else {
                return Err(SOURCE.into());
            };
            self.scope.return_unit(ret)?;
            self.mark(end_option, "StorageDead", option)?;
            let (dead_guards, ending) = split_at(dead, 3)?;
            self.end_temporaries(dead_guards, &guards)?;
            endings(ending, &[2, 1], "Return")?;
            let [
                live,
                binding,
                receiver_live,
                borrow,
                get_key,
                receiver_dead,
                payload_dead,
                confirm,
                option_dead,
                comparisons @ ..,
            ] = rows(some)?
            else {
                return Err(SOURCE.into());
            };
            let (payload, rhs) = assigned(binding)?;
            self.scope.temp(payload, ty)?;
            if rhs != &json!({"Use":[moved(&field(option,Some(1),0,ty)),"Yes"]}) {
                return Err(SOURCE.into());
            }
            let receiver = self.scope.shared(borrow, payload, ty)?;
            for (birth, death, place) in [
                (live, payload_dead, payload),
                (receiver_live, receiver_dead, receiver),
            ] {
                self.mark(birth, "StorageLive", place)?;
                self.mark(death, "StorageDead", place)?;
            }
            self.mark(option_dead, "StorageDead", option)?;
            self.mark(end_key, "StorageDead", &get_key["kind"]["Call"]["dest"])?;
            let narrow = Narrow {
                function: d.def_id,
                record: nominal,
                site: self.scope.site(cast)?,
            };
            (
                key_live,
                receiver,
                get_key,
                confirm,
                comparisons,
                Some(narrow),
                vec![event, option, payload, receiver],
            )
        } else {
            let [
                key_live,
                event_live,
                loan,
                get_key,
                event_end,
                confirm,
                comparisons @ ..,
            ] = remaining
            else {
                return Err(SOURCE.into());
            };
            if leaf.receiver != self.auth.event {
                return Err(SOURCE.into());
            }
            let event = self.scope.shared(loan, &self.event_place, self.event)?;
            self.mark(event_live, "StorageLive", event)?;
            self.mark(event_end, "StorageDead", event)?;
            (
                key_live,
                event,
                get_key,
                confirm,
                comparisons,
                None,
                vec![event],
            )
        };
        let key = self.scope.call(
            get_key,
            self.auth.key.def_id,
            1,
            &[moved(receiver)],
            &self.auth.key.signature["output"],
            &[2, 1],
        )?;
        self.mark(key_live, "StorageLive", key)?;
        fake_read(confirm, key)?;
        Ok((
            KeyRead {
                key,
                host: leaf.host,
                site: self.scope.site(get_key)?,
                narrow,
                locals,
            },
            comparisons,
        ))
    }

    fn compare<'c>(
        &self,
        steps: &'c [Value],
        key: &Value,
        text: &Value,
        label: &str,
    ) -> Result<(Compare<'c>, &'c [Value])> {
        let [
            condition_live,
            argument_live,
            view_live,
            loan_live,
            loan,
            as_str,
            forward,
            loan_end,
            label_live,
            promoted_live,
            promoted,
            prepare_label,
            compare,
            dispatch,
            tail @ ..,
        ] = steps
        else {
            return Err(SOURCE.into());
        };
        let owner = self.scope.shared(loan, key, &key["ty"])?;
        let as_string = typed_call(as_str)?;
        if !self
            .records
            .owned_text
            .validate_as_str_call(&as_string, true)?
        {
            return Err(SOURCE.into());
        }
        let view = &as_str["kind"]["Call"]["dest"];
        let view_ty = &view["ty"];
        if reference(view_ty, "Shared", self.scope.bound)? != text {
            return Err(SOURCE.into());
        }
        self.scope.call_values(
            as_str,
            host_window::target(&as_string),
            1,
            &[moved(owner)],
            view_ty,
        )?;
        let argument = self.scope.string_reborrow(forward, view, text)?;
        let (origin, prepared, ty) =
            self.scope
                .literal(self.records, promoted, prepare_label, label)?;
        if ty != text {
            return Err(SOURCE.into());
        }
        let result = self.scope.call_values(
            compare,
            self.auth.compare.def_id,
            2,
            &[moved(argument), moved(prepared)],
            &boolean(),
        )?;
        for (row, place) in [
            (condition_live, result),
            (view_live, view),
            (argument_live, argument),
            (loan_live, owner),
            (label_live, prepared),
            (promoted_live, origin),
        ] {
            self.mark(row, "StorageLive", place)?;
        }
        self.mark(loan_end, "StorageDead", owner)?;
        let (yes, no) = bool_arms(dispatch, result)?;
        Ok((
            Compare {
                view: as_str,
                call: compare,
                result,
                yes,
                no,
                close: [origin, prepared, view, argument],
                locals: [owner, view, argument, origin, prepared, result],
            },
            tail,
        ))
    }

    fn action<'c>(&self, block: &'c Value, close: &[&Value], save: bool) -> Result<Action<'c>> {
        let (retired, rest) = split_at(rows(block)?, close.len())?;
        self.end_temporaries(retired, close)?;
        let [
            prevent_live,
            prevent_event_live,
            prepare_event,
            prevent,
            prevent_event_end,
            prevent_end,
            finish_live,
            app_live,
            prepare_app,
            event_live,
            event_loan,
            finish,
            event_end,
            app_end,
            finish_end,
            returning,
        ] = rest
        else {
            return Err(SOURCE.into());
        };
        let pre_event = self
            .scope
            .shared(prepare_event, &self.event_place, self.event)?;
        let prevented = self.scope.call_values(
            prevent,
            self.auth.prevent.def_id,
            1,
            &[moved(pre_event)],
            self.scope.unit,
        )?;
        let (app, place, metadata) = borrow(prepare_app, "TwoPhaseMut")?;
        check_local(self.scope.slots, app)?;
        if reference(&app["ty"], "Mut", self.scope.bound)? != self.app
            || *place != self.app_place
            || *metadata != thin(self.scope.unit)
        {
            return Err(SOURCE.into());
        }
        let event = self
            .scope
            .shared(event_loan, &self.event_place, self.event)?;
        let finished = self.scope.call_values(
            finish,
            self.auth.finish.def_id,
            2,
            &[
                moved(app),
                moved(event),
                json!({"Const":bool_constant(save)}),
            ],
            self.scope.unit,
        )?;
        let temps = [
            (prevented, prevent_live, prevent_end),
            (pre_event, prevent_event_live, prevent_event_end),
            (finished, finish_live, finish_end),
            (app, app_live, app_end),
            (event, event_live, event_end),
        ];
        for (place, live, dead) in temps {
            self.mark(live, "StorageLive", place)?;
            self.mark(dead, "StorageDead", place)?;
        }
        self.scope.return_unit(returning)?;
        Ok(Action {
            prevent,
            finish,
            locals: temps.map(|(place, _, _)| place),
        })
    }

    fn end_temporaries(&self, rows: &[Value], places: &[&Value]) -> Result<()> {
        if rows.len() != places.len() {
            return Err(CLEANUP.into());
        }
        for (row, place) in rows.iter().zip(places) {
            self.mark(row, "StorageDead", place)?;
        }
        Ok(())
    }

    fn mark(&self, row: &Value, which: &str, place: &Value) -> Result<()> {
        marker(row, which, check_local(self.scope.slots, place)?)
    }
}

struct KeyRead<'a> {
    key: &'a Value,
    host: l::Id,
    site: u64,
    narrow: Option<Narrow>,
    locals: Vec<&'a Value>,
}

struct Compare<'a> {
    view: &'a Value,
    call: &'a Value,
    result: &'a Value,
    yes: &'a Value,
    no: &'a Value,
    close: [&'a Value; 4],
    locals: [&'a Value; 6],
}
struct Action<'a> {
    prevent: &'a Value,
    finish: &'a Value,
    locals: [&'a Value; 5],
}

fn use_bool<'a>(scope: &Scope<'_>, row: &'a Value, operand: &Value) -> Result<&'a Value> {
    let (place, rhs) = assigned(row)?;
    scope.temp(place, &boolean())?;
    if *rhs != json!({"Use":[operand,"Yes"]}) {
        return Err(SOURCE.into());
    }
    Ok(place)
}

fn split_at(rows: &[Value], count: usize) -> Result<(&[Value], &[Value])> {
    rows.split_at_checked(count).ok_or(SOURCE.into())
}

#[cfg(test)]
mod tests;
