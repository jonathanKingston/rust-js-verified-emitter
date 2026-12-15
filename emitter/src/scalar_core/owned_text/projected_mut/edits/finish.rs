//! Check the original optional edit selection and the closed finish schedule.
use super::*;
use crate::scalar_core::readonly_host_leaf::{self, Input, Output};

/// The caller previously authenticated all supplied local dependencies.
pub(crate) struct Authority<'a> {
    pub(crate) handler: &'a l::Declaration,
    pub(crate) target_id: &'a l::Declaration,
    pub(crate) closest: &'a l::Declaration,
    pub(crate) read_value: &'a l::Declaration,
    pub(crate) edit: &'a l::Declaration,
    pub(crate) apply: &'a l::Declaration,
    pub(crate) app: l::Id,
    pub(crate) event: l::Id,
    pub(crate) element: l::Id,
    pub(crate) editing_field: usize,
    pub(crate) model_field: usize,
    pub(crate) selector: &'a str,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct Witness {
    pub(crate) handler: l::Id,
    pub(crate) editing_field: usize,
    pub(crate) model_field: usize,
    pub(crate) selector: String,
    pub(crate) target_id: l::Id,
    pub(crate) closest_host: l::Id,
    pub(crate) closest_helper: l::Id,
    pub(crate) value_host: l::Id,
    pub(crate) edit: l::Id,
    pub(crate) apply: l::Id,
    pub(crate) editing: u64,
    pub(crate) target: u64,
    pub(crate) same_id: u64,
    pub(crate) closest: u64,
    pub(crate) clear: u64,
    pub(crate) value: u64,
    pub(crate) model: u64,
    pub(crate) view: u64,
    pub(crate) update: u64,
    pub(crate) persist: u64,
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
    editing: Value,
    model: Value,
    option: Value,
    u32_ty: Value,
    bool_ty: Value,
    copy_u32: Value,
    copy_bool: Value,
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
        let choices = [
            auth.handler,
            auth.target_id,
            auth.closest,
            auth.read_value,
            auth.edit,
            auth.apply,
        ];
        if choices
            .iter()
            .map(|decl| decl.def_id)
            .collect::<BTreeSet<_>>()
            .len()
            != choices.len()
            || choices.iter().any(|decl| {
                !declared(source, decl.def_id).is_ok_and(|original| ptr::eq(*decl, original))
            })
            || auth.editing_field == auth.model_field
        {
            return Err(SOURCE.into());
        }
        let scope = Scope::new(source, auth.handler, 3)?;
        let app_ref = local_type(scope.slots, 1)?;
        let event_ref = local_type(scope.slots, 2)?;
        let app = reference(app_ref, "Mut", scope.bound)?;
        let event = reference(event_ref, "Shared", scope.bound)?;
        let option = optional_u32(source)?;
        let bool_ty = boolean();
        let app_place = dereference(1, app_ref, app);
        let event_place = dereference(2, event_ref, event);
        let model = record_field(source, app, auth.model_field)?;
        let u32_ty = tag(json!({"Scalar":{"Integer":{"Unsigned":"U32"}}}));
        if record(source, app)?.def_id != auth.app
            || record(source, event)?.def_id != auth.event
            || auth.app == auth.event
            || auth.app == auth.element
            || auth.event == auth.element
            || record_field(source, app, auth.editing_field)? != option
            || *local_type(scope.slots, 3)? != bool_ty
        {
            return Err(SOURCE.into());
        }
        let editing = field(&app_place, None, auth.editing_field, &option);
        let model = field(&app_place, None, auth.model_field, &model);
        record(source, &model["ty"])?;
        closed(
            source,
            auth.handler,
            2,
            &[
                formal(0, app, "Mut"),
                formal(1, event, "Shared"),
                bool_ty.clone(),
            ],
            scope.unit,
        )?;
        closed(
            source,
            auth.target_id,
            1,
            &[formal(0, event, "Shared")],
            &option,
        )?;
        closed(
            source,
            auth.apply,
            1,
            &[formal(0, app, "Shared"), bool_ty.clone()],
            scope.unit,
        )?;
        Ok(Self {
            source,
            records,
            auth,
            scope,
            app,
            app_place,
            event,
            event_place,
            editing,
            model,
            option,
            u32_ty,
            bool_ty,
            copy_u32: readonly_host_leaf::copy_u32(source)?,
            copy_bool: readonly_host_leaf::copy_bool(source)?,
        })
    }

    fn check(&self) -> Result<Witness> {
        let [output_live, id_live, mention, dispatch, id_dead, tail @ ..] = rows(self.scope.body)?
        else {
            return Err(SOURCE.into());
        };
        marker(output_live, "StorageLive", 0)?;
        if mention["kind"] != json!({"PlaceMention":self.editing}) {
            return Err(SOURCE.into());
        }
        let (absent, present) = option_arms(dispatch, &self.editing)?;
        let [no_id_return] = rows(absent)? else {
            return Err(SOURCE.into());
        };
        self.scope.return_unit(no_id_return)?;
        endings(tail, &[3, 2, 1], "Return")?;
        let [
            copied_live,
            copied,
            save_id,
            copied_dead,
            confirm_id,
            same_live,
            lookup_live,
            event_live,
            loan,
            get_id,
            event_dead,
            lookup_switch,
            confirm_match,
            lookup_dead,
            test_live,
            test_value,
            check_match,
        ] = rows(present)?
        else {
            return Err(SOURCE.into());
        };
        let payload = field(&self.editing, Some(1), 0, &self.u32_ty);
        let copied_id = self.copy(copied, &payload, &self.copy_u32)?;
        let id = self.copy(save_id, copied_id, &self.copy_u32)?;
        self.mark(copied_live, "StorageLive", copied_id)?;
        self.mark(copied_dead, "StorageDead", copied_id)?;
        self.mark(id_live, "StorageLive", id)?;
        self.mark(id_dead, "StorageDead", id)?;
        fake_read(confirm_id, id)?;
        let event = self.scope.shared(loan, &self.event_place, self.event)?;
        let target = self.scope.call(
            get_id,
            self.auth.target_id.def_id,
            1,
            &[moved(event)],
            &self.option,
            &[3, 2, 1],
        )?;
        self.mark(event_live, "StorageLive", event)?;
        self.mark(event_dead, "StorageDead", event)?;
        self.mark(lookup_live, "StorageLive", target)?;
        self.mark(lookup_dead, "StorageDead", target)?;
        let (none, some) = option_arms(lookup_switch, target)?;
        let [no_target] = rows(none)? else {
            return Err(SOURCE.into());
        };
        let same = self.assign_value(
            no_target,
            &self.bool_ty,
            &json!({"Const":bool_constant(false)}),
        )?;
        self.mark(same_live, "StorageLive", same)?;
        fake_read(confirm_match, same)?;
        let [
            target_live,
            read_target,
            left_live,
            copy_left,
            right_live,
            copy_right,
            compare,
            right_dead,
            left_dead,
            target_dead,
        ] = rows(some)?
        else {
            return Err(SOURCE.into());
        };
        let target_copy = self.copy(
            read_target,
            &field(target, Some(1), 0, &self.u32_ty),
            &self.copy_u32,
        )?;
        let left = self.copy(copy_left, target_copy, &self.copy_u32)?;
        let right = self.copy(copy_right, id, &self.copy_u32)?;
        for (place, live, dead) in [
            (target_copy, target_live, target_dead),
            (left, left_live, left_dead),
            (right, right_live, right_dead),
        ] {
            self.mark(live, "StorageLive", place)?;
            self.mark(dead, "StorageDead", place)?;
        }
        if compare["kind"] != json!({"Assign":[same,{"BinaryOp":["Eq",moved(left),moved(right)]}]})
        {
            return Err(SOURCE.into());
        }
        let test = self.copy(test_value, same, &self.copy_bool)?;
        self.mark(test_live, "StorageLive", test)?;
        let (same_row, other_row) = bool_arms(check_match, test)?;
        let [skip, close_test, close_same] = rows(other_row)? else {
            return Err(SOURCE.into());
        };
        self.scope.return_unit(skip)?;
        self.mark(close_test, "StorageDead", test)?;
        self.mark(close_same, "StorageDead", same)?;
        let selection = [
            self.scope.site(dispatch)?,
            self.scope.site(get_id)?,
            self.scope.site(compare)?,
        ];
        let (witness, additional) = self.same_row(same_row, id, same, test, selection)?;
        let mut live = vec![
            copied_id,
            id,
            event,
            target,
            same,
            target_copy,
            left,
            right,
            test,
        ];
        live.extend(additional);
        self.scope.distinct(3, &live)?;
        Ok(witness)
    }

    fn same_row<'c>(
        &self,
        block: &'c Value,
        id: &Value,
        same: &Value,
        test: &Value,
        [editing, target, same_id]: [u64; 3],
    ) -> Result<(Witness, Vec<&'c Value>)> {
        let [
            test_end,
            option_live,
            event_live,
            loan,
            selector_live,
            global_live,
            global,
            selector,
            closest,
            selector_end,
            event_end,
            select,
            global_end,
            option_end,
            same_end,
            id_end,
            tail @ ..,
        ] = rows(block)?
        else {
            return Err(SOURCE.into());
        };
        self.mark(test_end, "StorageDead", test)?;
        self.mark(same_end, "StorageDead", same)?;
        self.mark(id_end, "StorageDead", id)?;
        endings(tail, &[3, 2, 1], "Return")?;
        let element = crate::scalar_core::owned_text::adt(self.auth.element, None);
        record(self.source, &element)?;
        let optional = option_of(self.source, &element)?;
        let borrowed_event = self.scope.shared(loan, &self.event_place, self.event)?;
        let (global_text, selector_text, text_type) =
            self.scope
                .literal(self.records, global, selector, self.auth.selector)?;
        let (closest_host, closest_helper) = if self.auth.closest.src == "Normal" {
            let selected =
                readonly_host_leaf::lookup::checked(self.source, self.auth.closest, self.records)?;
            if selected.receiver != self.auth.event || selected.element != self.auth.element {
                return Err(SOURCE.into());
            }
            (selected.host, selected.helper)
        } else {
            let leaf = readonly_host_leaf::check(self.source, self.auth.closest, self.records)?;
            if leaf.receiver != self.auth.event
                || leaf.arguments != [Input::ReceiverField(0), Input::Argument(1)]
                || !matches!(leaf.result,Output::OptionalRecord{record,..} if record==self.auth.element)
                || leaf.static_text_argument.is_some()
            {
                return Err(SOURCE.into());
            }
            (leaf.host, leaf.helper().ok_or(SOURCE)?)
        };
        let field_option = self.scope.call(
            closest,
            self.auth.closest.def_id,
            2,
            &[moved(borrowed_event), moved(selector_text)],
            &optional,
            &[3, 2, 1],
        )?;
        for (place, live, dead) in [
            (field_option, option_live, option_end),
            (borrowed_event, event_live, event_end),
            (global_text, global_live, global_end),
            (selector_text, selector_live, selector_end),
        ] {
            self.mark(live, "StorageLive", place)?;
            self.mark(dead, "StorageDead", place)?;
        }
        let (none, some) = option_arms(select, field_option)?;
        let [absent] = rows(none)? else {
            return Err(SOURCE.into());
        };
        self.scope.return_unit(absent)?;
        let [
            field_live,
            read_field,
            none_live,
            make_none,
            clear,
            none_end,
            changed_live,
            initial,
            confirm_changed,
            test_live,
            test,
            save,
            test_end,
            apply_live,
            apply_loan_live,
            apply_loan,
            changed_argument_live,
            read_changed,
            apply,
            changed_argument_end,
            apply_loan_end,
            apply_end,
            ret,
            changed_end,
            field_end,
        ] = rows(some)?
        else {
            return Err(SOURCE.into());
        };
        let field = self.assign_value(
            read_field,
            &element,
            &moved(&field(field_option, Some(1), 0, &element)),
        )?;
        let (empty, created) = assigned(make_none)?;
        self.scope.temp(empty, &self.option)?;
        if *created != json!({"Aggregate":[{"Adt":[self.option["Untagged"]["Adt"],0,null]},[]]})
            || clear["kind"] != json!({"Assign":[self.editing,{"Use":[moved(empty),"Yes"]}]})
        {
            return Err(SOURCE.into());
        }
        let changed = self.assign_value(
            initial,
            &self.bool_ty,
            &json!({"Const":bool_constant(false)}),
        )?;
        fake_read(confirm_changed, changed)?;
        let test_flag = self.copy(test, &local_place(3, &self.bool_ty), &self.copy_bool)?;
        let (yes, no) = bool_arms(save, test_flag)?;
        if !rows(no)?.is_empty() {
            return Err(SOURCE.into());
        }
        let body = self.update(yes, id, field, changed, text_type)?;
        let app_loan = self.scope.shared(apply_loan, &self.app_place, self.app)?;
        let changed_value = self.copy(read_changed, changed, &self.copy_bool)?;
        let returned = self.scope.call(
            apply,
            self.auth.apply.def_id,
            1,
            &[moved(app_loan), moved(changed_value)],
            self.scope.unit,
            &[3, 2, 1],
        )?;
        self.scope.return_unit(ret)?;
        for (place, live, dead) in [
            (field, field_live, field_end),
            (empty, none_live, none_end),
            (changed, changed_live, changed_end),
            (test_flag, test_live, test_end),
            (returned, apply_live, apply_end),
            (app_loan, apply_loan_live, apply_loan_end),
            (changed_value, changed_argument_live, changed_argument_end),
        ] {
            self.mark(live, "StorageLive", place)?;
            self.mark(dead, "StorageDead", place)?;
        }
        let mut locals = vec![
            field_option,
            borrowed_event,
            global_text,
            selector_text,
            field,
            empty,
            changed,
            test_flag,
            returned,
            app_loan,
            changed_value,
        ];
        locals.extend(body.locals);
        Ok((
            Witness {
                handler: self.auth.handler.def_id,
                editing_field: self.auth.editing_field,
                model_field: self.auth.model_field,
                selector: self.auth.selector.into(),
                target_id: self.auth.target_id.def_id,
                closest_host,
                closest_helper,
                value_host: body.host,
                edit: self.auth.edit.def_id,
                apply: self.auth.apply.def_id,
                editing,
                target,
                same_id,
                closest: self.scope.site(closest)?,
                clear: self.scope.site(clear)?,
                value: body.value,
                model: body.model,
                view: body.view,
                update: body.update,
                persist: self.scope.site(apply)?,
            },
            locals,
        ))
    }

    fn update<'c>(
        &self,
        block: &'c Value,
        id: &Value,
        field: &Value,
        changed: &Value,
        text_type: &Value,
    ) -> Result<Body<'c>> {
        let [
            text_live,
            field_live,
            field_loan,
            get_value,
            field_end,
            confirm_text,
            result_live,
            activation_live,
            model_live,
            capture,
            reserve,
            id_live,
            copy_id,
            view_arg_live,
            view_live,
            text_loan_live,
            text_loan,
            as_str,
            prepare,
            text_loan_end,
            invoke,
            view_arg_end,
            id_end,
            activation_end,
            write_result,
            result_end,
            view_end,
            model_end,
            release,
            text_end,
        ] = rows(block)?
        else {
            return Err(SOURCE.into());
        };
        let leaf = readonly_host_leaf::check(self.source, self.auth.read_value, self.records)?;
        if leaf.receiver != self.auth.element
            || leaf.arguments != [Input::ReceiverField(0)]
            || leaf.result != Output::OwnedString
            || leaf.static_text_argument.is_some()
        {
            return Err(SOURCE.into());
        }
        let receiver = self.scope.shared(field_loan, field, &field["ty"])?;
        let string = &self.auth.read_value.signature["output"];
        let text = self.scope.call(
            get_value,
            self.auth.read_value.def_id,
            1,
            &[moved(receiver)],
            string,
            &[3, 2, 1],
        )?;
        fake_read(confirm_text, text)?;
        let (model, captured, meta) = borrow(capture, "Mut")?;
        let model_local = check_local(self.scope.slots, model)?;
        let model_ty = reference(&model["ty"], "Mut", self.scope.bound)?;
        if captured != &self.model
            || model_ty != &self.model["ty"]
            || *meta != thin(self.scope.unit)
        {
            return Err(SOURCE.into());
        }
        let (reservation, source, metadata) = borrow(reserve, "TwoPhaseMut")?;
        check_local(self.scope.slots, reservation)?;
        if reference(&reservation["ty"], "Mut", self.scope.bound)? != model_ty
            || *source != dereference(model_local, &model["ty"], model_ty)
            || *metadata != thin(self.scope.unit)
        {
            return Err(SOURCE.into());
        }
        let id_arg = self.copy(copy_id, id, &self.copy_u32)?;
        let owner = self.scope.shared(text_loan, text, string)?;
        let view_call = typed_call(as_str)?;
        if !self
            .records
            .owned_text
            .validate_as_str_call(&view_call, true)?
        {
            return Err(SOURCE.into());
        }
        let view = &as_str["kind"]["Call"]["dest"];
        let view_ref = &view["ty"];
        if reference(view_ref, "Shared", self.scope.bound)? != text_type {
            return Err(SOURCE.into());
        }
        self.scope.call_values(
            as_str,
            host_window::target(&view_call),
            1,
            &[moved(owner)],
            view_ref,
        )?;
        let arg = self.scope.string_reborrow(prepare, view, text_type)?;
        closed(
            self.source,
            self.auth.edit,
            2,
            &[
                formal(0, model_ty, "Mut"),
                self.u32_ty.clone(),
                formal(1, text_type, "Shared"),
            ],
            &self.bool_ty,
        )?;
        let result = self.scope.call_values(
            invoke,
            self.auth.edit.def_id,
            2,
            &[moved(reservation), moved(id_arg), moved(arg)],
            &self.bool_ty,
        )?;
        if write_result["kind"] != json!({"Assign":[changed,{"Use":[moved(result),"Yes"]}]}) {
            return Err(SOURCE.into());
        }
        validate_string_cleanup(
            self.source,
            self.records,
            &self.scope,
            text,
            &[as_str, invoke],
            release,
            &[3, 2, 1],
        )?;
        let temps = [
            (receiver, field_live, field_end),
            (text, text_live, text_end),
            (model, model_live, model_end),
            (reservation, activation_live, activation_end),
            (id_arg, id_live, id_end),
            (owner, text_loan_live, text_loan_end),
            (view, view_live, view_end),
            (arg, view_arg_live, view_arg_end),
            (result, result_live, result_end),
        ];
        for (place, live, dead) in temps {
            self.mark(live, "StorageLive", place)?;
            self.mark(dead, "StorageDead", place)?;
        }
        Ok(Body {
            host: leaf.host,
            value: self.scope.site(get_value)?,
            model: self.scope.site(capture)?,
            view: self.scope.site(as_str)?,
            update: self.scope.site(invoke)?,
            locals: temps.map(|(place, _, _)| place),
        })
    }

    fn mark(&self, row: &Value, which: &str, place: &Value) -> Result<()> {
        marker(row, which, check_local(self.scope.slots, place)?)
    }

    fn assign_value<'c>(&self, row: &'c Value, ty: &Value, operand: &Value) -> Result<&'c Value> {
        let (destination, rhs) = assigned(row)?;
        self.scope.temp(destination, ty)?;
        if *rhs != json!({"Use":[operand,"Yes"]}) {
            return Err(SOURCE.into());
        }
        Ok(destination)
    }

    fn copy<'c>(&self, row: &'c Value, origin: &Value, copy: &Value) -> Result<&'c Value> {
        self.assign_value(row, &origin["ty"], &json!({"Copy":[origin,copy]}))
    }
}

struct Body<'a> {
    host: l::Id,
    value: u64,
    model: u64,
    view: u64,
    update: u64,
    locals: [&'a Value; 9],
}

#[cfg(test)]
mod tests;
