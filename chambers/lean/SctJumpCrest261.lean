import SctJumpPersist261

/-! Circuits in a one-well closure must
    be affine homoclinics at the upper saddle. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Jump
open FourCycles Confinement
variable {v:Site} {m n:Plane}
structure Crest (v:Site) (m:Plane):Prop where
  eval:vel (F v) m=0
  neg:det (F v) m<0
namespace Crest
variable (h:Crest v m) (hw:Well (decode v))
include h hw
theorem pos:0<m.2:=hw.saddles h.eval h.neg
theorem form:m=((decode v).xNull m.2,m.2):=(equilibrium_form _ hw.bound (h.pos hw).le ((Ascend.evalu ..).trans h.eval)).2.1
theorem root:(decode v).R m.2=0:=(null hw.mode h.eval).2
theorem rises : 0<slope (decode v) m.2:=by
  have hd: (decode v).field.det m<0:=(Ascend.determinant ..).trans_lt h.neg
  rw [h.form hw,det_eq _ (h.pos hw).ne'] at hd
  exact pos_of_mul_neg_right hd (neg_nonpos.mpr (h.pos hw).le)
theorem above:(decode v).A<m.2:=lt_of_not_ge fun e=>
  (h.rises hw).not_gt (slope_neg _ hw.bound (h.pos hw) (.inl e))
theorem further {y:ℝ} (hy:m.2<y):0<(decode v).R y:=by
  have hs:StrictMonoOn (decode v).R (Ici m.2):=by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x hx=>(slope_deriv _ ((h.pos hw).trans_le hx).ne').continuousAt.continuousWithinAt
    intro t ht
    have ht':t∈Ici m.2:=interior_subset ht
    have hp:0<t:=(h.pos hw).trans_le ht'
    rw [(slope_deriv _ hp.ne').deriv]
    exact (h.rises hw).trans_le ((slope_increasing _ hw.bound hw.mode.2.1).monotoneOn (h.pos hw) hp ht')
  exact (h.root hw).symm.trans_lt (hs (show m.2≤m.2 from le_rfl) hy.le hy)
theorem unique (k:Crest v n):m=n:=by
  rcases lt_trichotomy m.2 n.2 with ho|ho|ho
  · exact ((h.further hw ho).ne' (k.root hw)).elim
  · exact (h.form hw).trans (by rw [ho];exact (k.form hw).symm)
  exact ((k.further hw ho).ne' (h.root hw)).elim
end Crest

def Curl (v:Site) (m:Plane):=∃ z:ℝ→Plane,(field (F v)).Solution z ∧ (∃ s t,z s≠z t) ∧
    Tendsto z atBot (𝓝 m) ∧ Tendsto z atTop (𝓝 m)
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

theorem Well.curl (h:Well (decode v)) (he:circuit (F v)):∃ m,Crest v m ∧ Curl v m:=by
  obtain ⟨N⟩:=network_of_circuit he
  have hi:=N.interior (infinite_good h.mode) (by rw [tag h.mode];norm_num)
  have hc (a:Space) (ha:a∈N.knots) : Crest v (affine a):=by
    have hb:=N.isSaddle ha
    have hw:=hi a (N.knot_mem ha)
    exact ⟨(finite_zero hw.ne' hb.2.1).2,(hb.2.2.resolve_right (fun e=>hw.ne' e.1)).2⟩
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
end Chambers.Sct.Jump
