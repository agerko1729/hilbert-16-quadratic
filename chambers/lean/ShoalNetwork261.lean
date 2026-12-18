import ShoalNorth261

/-! In the split chart any circuit is the upper saddle loop.
    This remains true at coalescence of the opposite pair. -/
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Sct.Jump.Shoal
open FourCycles Confinement Wire
variable {u v:Site} {f:Coeff} {m:Plane} {a:Site→Plane} {x y z:ℝ} {c:Knot v}
variable {p:Params}
private theorem speed {g:ℝ→ℝ} {x:ℝ} (hc:Continuous g) (hg:∀ t,0<g t)
    (hx:0<x) (hl:Tendsto g atBot (𝓝 x)) (hr:Tendsto g atTop (𝓝 x)):Speed g:=by
  obtain ⟨a,ha⟩:=eventually_atBot.mp (hl.eventually_const_lt (half_lt_self hx))
  obtain ⟨b,hb⟩:=eventually_atTop.mp (hr.eventually_const_lt (half_lt_self hx))
  obtain ⟨t,_,ht⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (le_max_left a b)) hc.continuousOn
  refine ⟨hc,min (x/2) (g t),lt_min (half_pos hx) (hg t),fun s=>?_⟩
  rcases le_total s a with h|h
  · exact (min_le_left ..).trans (ha s h).le
  rcases le_total b s with h'|h'
  · exact (min_le_left ..).trans (hb s h').le
  exact (min_le_right ..).trans (ht ⟨h,h'.trans (le_max_right ..)⟩)


theorem High.roof (h:High (decode v)) (N:Network (F v)):∀z∈N.support,0<z.1.2:=by
  have hi:=N.interior (infinite_good h.mode) (by rw [tag h.mode];norm_num)
  have hc (a:Space) (ha:a∈N.knots) : Crest v (affine a):=by
    have hb:=N.isSaddle ha
    have hw:=hi a (N.knot_mem ha)
    exact ⟨(finite_zero hw.ne' hb.2.1).2,(hb.2.2.resolve_right (fun e=>hw.ne' e.1)).2⟩

  have hh:N.Sided (fun s:Space=>s.1.2):=by
    refine N.sided_of_up (fun _ _=>continuousAt_fst.snd) ?_ (fun _ _ _ e t=>(e.orbit.Y t).differentiableAt) ?_
    · intro a ha he
      exact Jump.height h.mode _ (hc _ ha).eval (by change a.1.2/a.2=0;rw [he,zero_div])
    intro a b z e u hu
    have hw:=hi _ (N.track_mem e u)
    have ha:=h.mode.1
    have hq:=h.mode.2.2.1
    change 0<deriv (fun t=>(z t).1.2) u
    rw [(e.orbit.Y u).deriv]
    simp [compact,hom,F,Bautin.model,hu]
    positivity
  rcases hh with hh|hh
  · exact hh
  have low (a:Space) (ha:a∈N.support):(affine a).2<0:=div_neg_of_neg_of_pos (hh _ ha) (hi _ ha)
  obtain ⟨a,ha⟩:=N.inhabit
  obtain ⟨b,z,hz⟩:=N.leaves ha
  have h₁:=hi a (N.knot_mem ha)
  have h₂:=hi b (N.knot_mem hz.right)
  have hh: a=b:=(Lift.up_affine (N.isSaddle ha).1 h₁).symm.trans
    ((congrArg Lift.up (h.lower_unique (hc a ha) (hc b hz.right) (low _ (N.knot_mem ha)) (low _ (N.knot_mem hz.right)))).trans (Lift.up_affine (N.isSaddle hz.right).1 h₂))
  subst b
  have hpos (t:ℝ):0<(z t).2:=hi _ (N.track_mem hz t)
  let w:=speed hz.orbit.cont.snd hpos h₁ hz.start.snd_nhds hz.stop.snd_nhds
  let γ:=(affine ∘ z) ∘ w.iso.symm
  have ode : (field (F v)).Solution γ := by
    intro t
    rw [field_eval]
    have hw:=(hpos (w.iso.symm t)).ne'
    have hh:=(hz.orbit.affine_rate hw).scomp t (w.backwards t)
    rw [smul_smul,inv_mul_cancel₀ hw,one_smul] at hh
    exact hh
  have hg:=(Ridge.affine_cont h₁).tendsto

  have hv:Trench (decode v) γ:=by
    refine ⟨h,?_,fun t=>low _ (N.track_mem hz _)⟩
    intro t
    rw [Ascend.evalu]
    simpa only [field_eval,F] using ode t
  have he:=hv.loop ⟨h.height (hc _ ha).eval,low _ (N.knot_mem ha)⟩
    ((hg.comp hz.start).comp w.iso.symm.tendsto_atBot) ((hg.comp hz.stop).comp w.iso.symm.tendsto_atTop)
  have hr:γ=fun _=>γ 0:=funext he
  have hm := (ode 0).deriv
  rw [field_eval] at hm
  have h' : deriv γ 0 = 0 := by rw [hr, deriv_const]
  exact (hz.orbit.affine_moving (hpos _).ne' (hm.symm.trans h')).elim

theorem High.track (h:High (decode v)) {g:ℝ→Space} (hg:Limit.connection (F v) g) (t:ℝ):g t∈Jump.roof:=by
  obtain ⟨N,_,_,he⟩:=hg
  exact (h.roof N _ (N.track_mem he t)).le
theorem High.curl (h:High (decode v)) (he:circuit (F v)):∃ m,North v m ∧ Curl v m:=by
  obtain ⟨N⟩:=network_of_circuit he
  have hi:=N.interior (infinite_good h.mode) (by rw [tag h.mode];norm_num)
  have hc (a:Space) (ha:a∈N.knots) : North v (affine a):=by
    have hb:=N.isSaddle ha
    have hw:=hi a (N.knot_mem ha)
    exact ⟨⟨(finite_zero hw.ne' hb.2.1).2,(hb.2.2.resolve_right (fun e=>hw.ne' e.1)).2⟩,div_pos (h.roof N _ (N.knot_mem ha)) hw⟩
  obtain ⟨a,ha⟩:=N.inhabit
  obtain ⟨b,z,hz⟩:=N.leaves ha
  have h₁:=hi a (N.knot_mem ha)
  have h₂:=hi b (N.knot_mem hz.right)
  have hh: a=b:=(Lift.up_affine (N.isSaddle ha).1 h₁).symm.trans
    ((congrArg Lift.up ((hc a ha).unique h (hc b hz.right))).trans (Lift.up_affine (N.isSaddle hz.right).1 h₂))
  subst b
  have hpos (t:ℝ):0<(z t).2:=hi _ (N.track_mem hz t)
  let w:=speed hz.orbit.cont.snd hpos h₁ hz.start.snd_nhds hz.stop.snd_nhds
  let γ:=(affine ∘ z) ∘ w.iso.symm
  have ode : (field (F v)).Solution γ := by
    intro t
    rw [field_eval]
    have hw:=(hpos (w.iso.symm t)).ne'
    have hh:=(hz.orbit.affine_rate hw).scomp t (w.backwards t)
    rw [smul_smul,inv_mul_cancel₀ hw,one_smul] at hh
    exact hh
  have hg:=(Ridge.affine_cont h₁).tendsto
  refine ⟨affine a,hc _ ha,γ,ode,?_,(hg.comp hz.start).comp w.iso.symm.tendsto_atBot,
    (hg.comp hz.stop).comp w.iso.symm.tendsto_atTop⟩
  by_contra! hn
  have he : γ = fun _ => γ 0 := funext (fun t => hn t 0)
  have hh := (ode 0).deriv
  rw [field_eval] at hh
  have h' : deriv γ 0 = 0 := by rw [he, deriv_const]
  exact hz.orbit.affine_moving (hpos _).ne' (hh.symm.trans h')

theorem High.upper_roof {v : Sct.Jump.Site} (h : High (Sct.Jump.decode v)) :
    Limit.LocalUpper (Sct.Jump.F v) Sct.Jump.roof:=by
  have hi:=Sct.Jump.infinite_good h.mode
  refine ⟨Limit.cardinal_fixed (Sct.Jump.few h.mode) hi,?_⟩
  intro p hp hS hn
  rcases hp.1.2.eq_or_lt with he|hw
  · have hh : p = (p.1,0) := Prod.ext rfl he.symm
    rw [hh] at hp ⊢
    exact Local.equator hi hp
  · have hm : 0≤(affine p).2:=div_nonneg hS hw.le
    exact Local.interior_of_hyp hp (h.top (finite_zero hw.ne' hp.2).2 hm) (fun h e=>hn ⟨hp,hw,h,e⟩) hw


theorem High.no_circuit (h : High (decode v)) (hs : ¬circuit (F v)) :
    ∀ᶠ w in 𝓝 v,High (decode w) → ¬circuit (F w):=by
  apply Filter.mem_iff_ultrafilter.mpr
  intro l hl
  by_contra hn
  have ht : ∀ᶠ i in (l:Filter Site),High (decode i) ∧ circuit (F i):=by
    filter_upwards [Ultrafilter.eventually_not.mpr hn] with z hz
    push Not at hz
    exact hz
  apply hs
  apply Limit.local_circuit h.upper_roof closed_roof _
    ((works (v:=v) h.mode.2.2.1).tendsto.mono_left hl) (ht.mono fun _ h=>h.2)
  filter_upwards [ht,(range_near h.mode).filter_mono hl] with z hz hr _ hh t
  exact hz.1.track hh t


end Chambers.Sct.Jump.Shoal
