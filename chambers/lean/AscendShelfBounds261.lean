import AscendShelfRoot261

/-! Bounds at any finite limit of physical saturated
triples in the open angular chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles One
variable {x : U} {v : Site} {p : Params}

theorem strength_radius (hp : LargerSide p) (hs : Focused.strength p≤5) : p.A≤largeRadius p := by
  have hq := hp.left
  have h₁ : 0<1+2*p.q := by positivity
  have hv : largeRadius p=(4-2*p.q)/(1+2*p.q) := by
    change 2*(1+2*((1-p.q)/p.q))/(3+(1-p.q)/p.q)=_
    rw [show 3+(1-p.q)/p.q=(1+2*p.q)/p.q by field_simp;ring]
    field_simp
    ring
  rw [hv,le_div_iff₀ h₁]
  unfold Focused.strength at hs
  linarith only [hs]

structure Frame (p : Params) : Prop where
  side : LargerSide p
  cut : (1+2*index p)^2≤secondRoot p
  size : Focused.strength p≤5
  soft : Soft p

theorem Frame.beta (h : Frame p) : 0<p.β := by
  have hi : 0 < index p := div_pos (sub_pos.mpr h.side.right) h.side.left
  apply (div_pos_iff_of_pos_right (neg_pos.mpr h.side.theta)).mp
  have hs := h.cut
  unfold secondRoot at hs
  nlinarith only [hi,hs]

theorem Frame.box (h : Frame p) (ht : height p (base p)=0) (hq : 1/3<p.q) :
    ∃ b,FullBox p b :=
  pole_box h.side ht hq (strength_radius h.side h.size) h.cut

theorem Touch.frame (h : Touch x v) (hp : LargerSide (form v)) : Frame (form v) := by
  have hq : 0<v.1.1 := hp.left
  have hk : 0<1-v.1.1 := sub_pos.mpr hp.right
  have ha : 0<v.2.1 := hp.pos
  have he : ContinuousAt (fun w => secondRoot (form w)) v := by
    unfold secondRoot
    apply continuousAt_const.fun_add
    refine ContinuousAt.div ?_ ?_ (neg_pos.mpr hp.theta).ne'
    · simp only [form,Params.β,Params.R,Params.xNull];fun_prop (disch:=positivity)
    simp only [form,Params.θ,Params.k];fun_prop (disch:=positivity)
  have hi : ContinuousAt (fun w => (1+2*index (form w))^2) v := by
    simp only [form,index,Params.k];fun_prop (disch:=positivity)
  have hh : Continuous (fun w => Focused.strength (form w)) := by
    simp only [form,Focused.strength];fun_prop
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp h
  have hz' (n : ℕ) : (1+2*index (form (z n)))^2≤secondRoot (form (z n)) ∧
      Focused.strength (form (z n))≤5 ∧ Short (form (z n)) := by
    obtain ⟨hw,hb,_,m,⟨s⟩⟩ := (hz n).1
    obtain ⟨b,hh⟩ := s.full_box hw hb.le
    exact ⟨hh.cut,hh.ceiling_strength hw,s.full_short hw hb.le hh⟩
  refine ⟨hp,le_of_tendsto_of_tendsto (hi.tendsto.comp ht) (he.tendsto.comp ht)
      (Eventually.of_forall (fun n => (hz' n).1)),le_of_tendsto ((hh.tendsto v).comp ht)
      (Eventually.of_forall (fun n => (hz' n).2.1)),?_⟩
  intro y hy
  have hc : ContinuousAt (fun w => (form w).R y) v := by
    have hh : 0<y := hy.1
    simp only [form,Params.R,Params.xNull];fun_prop (disch:=positivity)
  apply ge_of_tendsto (hc.tendsto.comp ht)
  filter_upwards [ht.snd_nhds.fst_nhds.eventually (Ioi_mem_nhds hy.2)] with n hn
  exact ((hz' n).2.2 y ⟨hy.1,hn⟩).le

theorem GoodPair.full (h : GoodPair x v) : ∃ b,FullBox (form v) b :=
  (h.1.frame h.2.range).box ((height_form v).trans (grounded h.2.focus)) h.2.index

end Chambers.Ascend.Shelf