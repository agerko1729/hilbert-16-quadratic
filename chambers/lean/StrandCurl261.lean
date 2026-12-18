import StrandAgree261

/-! A match of the two horizontal turning
    points forces an actual saddle loop. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Wire
open FourCycles
open ChamberTimeIntegral (Column)
open ChamberEndpointVariation (Family move)

variable {v:Site} {m:Plane} {b:ℝ}
theorem joining (r:Rail v m 1 b) (s:Rail v m (-1) b):Curl v m:=by
  let x(t:ℝ):=if t≤0 then r.z t else s.z (-t)
  have hl:EqOn x r.z (Iic 0):=fun t ht=>ite_eq_left ht
  have hr:EqOn x (fun t=>s.z (-t)) (Ici 0):=by
    intro t ht
    rcases (show 0≤t from ht).eq_or_lt with he|he
    · subst t;simp [x,r.start,s.start]
    exact ite_eq_right he.not_ge
  have hd:(field (F v)).Solution x:=by
    intro t
    have h₁ (h:t≤0):HasDerivWithinAt x ((field (F v)).eval (x t)) (Iic 0) t:=by
      have he:=r.ode t h
      rw [one_smul,←field_eval,←hl h] at he
      exact he.hasDerivWithinAt.congr hl (hl h)
    have h₂ (h:0≤t):HasDerivWithinAt x ((field (F v)).eval (x t)) (Ici 0) t:=by
      have he:=(s.ode (-t) (neg_nonpos.mpr h)).scomp t (hasDerivAt_neg t)
      rw [scaled,smul_smul,neg_one_mul,neg_neg,one_smul] at he
      rw [hr h]
      exact he.hasDerivWithinAt.congr hr (hr h)
    rcases lt_trichotomy t 0 with h|rfl|h
    · exact (h₁ h.le).hasDerivAt (Iic_mem_nhds h)
    · exact ((h₁ le_rfl).union (h₂ le_rfl)).hasDerivAt (by rw [Iic_union_Ici];exact Filter.univ_mem)
    exact (h₂ h.le).hasDerivAt (Ici_mem_nhds h)
  have h₁:Tendsto x atBot (𝓝 m):=r.limit.congr' ((eventually_le_atBot 0).mono fun _ ht=>(hl ht).symm)
  have h₂:Tendsto x atTop (𝓝 m):=(s.limit.comp tendsto_neg_atTop_atBot).congr'
    ((eventually_ge_atTop 0).mono fun _ ht=>(hr ht).symm)
  have hs:x 0=m → False:=fun e=>by
    have he: b=m.2:=by simpa [x,r.start] using congrArg Prod.snd e
    exact (r.small.trans r.top).ne he
  refine ⟨x,hd,?_,h₁,h₂⟩
  by_contra! he
  exact hs (tendsto_nhds_unique (tendsto_const_nhds.congr' (.of_forall fun t=>he 0 t)) h₁)

theorem summit (h:Crest v m):saddle (F v) (Lift.up m):=by
  refine ⟨Lift.up_disk _,?_,.inl ⟨Wheel.up_pos _,by rw [Lift.affine_up];exact h.neg⟩⟩
  have hz:HasDerivAt (fun _:ℝ=>m) (vel (F v) m) 0:=by rw [h.eval];exact hasDerivAt_const _ _
  have hh:Lift.speed m • compact (F v) (Lift.up m)=0:=(Lift.up_rate (f:=F v) hz).unique (hasDerivAt_const _ _)
  exact (smul_eq_zero.mp hh).resolve_left (Lift.speed_pos _).ne'
theorem circuit_of_curl (h:Crest v m) (hc:Curl v m):circuit (F v):=by
  obtain ⟨x,hx,hm,hl,hr⟩:=hc
  have hk(t:ℝ):vel (F v) (x t)≠0:=by
    intro he
    have h:(field (F v)).Solution (fun _=>x t):=fun s=>by rw [field_eval,he];exact hasDerivAt_const s _
    have h₁:=hx.unique h (a:=t) rfl
    obtain ⟨u,w,he⟩:=hm
    exact he ((congrFun h₁ u).trans (congrFun h₁ w).symm)
  have hz:Speed (Lift.speed ∘ x):=by
    refine ⟨Lift.continuous_speed.comp (continuous_iff_continuousAt.mpr (fun t=>(hx t).continuousAt)),1,one_pos,?_⟩
    intro t
    have he: (Lift.up (x t)).2≤1:=by
      have he:=(Lift.up_disk (x t)).1
      nlinarith only [he,sq_nonneg (Lift.up (x t)).1.1,sq_nonneg (Lift.up (x t)).1.2]
    rw [Lift.height,inv_le_one₀ (Lift.speed_pos _)] at he
    exact he
  let z:=(Lift.up ∘ x) ∘ hz.iso.symm
  have ha:Trajectory (F v) z:=by
    refine ⟨fun _=>Lift.up_disk _,?_,?_⟩
    · intro t
      have ho:=hx (hz.iso.symm t)
      rw [field_eval] at ho
      have hh:=(Lift.up_rate ho).scomp t (hz.backwards t)
      rw [smul_smul] at hh
      simpa only [comp_apply,inv_mul_cancel₀ (Lift.speed_pos _).ne',one_smul,z] using hh
    intro t he
    have hh: (z t).2≠0:=(Wheel.up_pos _).ne'
    have hg:=(finite_zero hh he).2
    simp only [z,comp_apply,Lift.affine_up] at hg
    exact hk _ hg
  have hp:=Lift.continuous_up.tendsto m
  exact ⟨_,.single ⟨summit h,summit h,z,ha,(hp.comp hl).comp hz.iso.symm.tendsto_atBot,
    (hp.comp hr).comp hz.iso.symm.tendsto_atTop⟩⟩
end Chambers.Sct.Jump.Wire
