import SecCarry261

/-! In the sector with positive saddle trace through
the node, every negative first sign reaches a transverse
zero while keeping both trace tests and both gaps. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecPair.Base
variable {P : Base} {s t : ℝ} {f : Coeff}

structure Good (P : Base) : Prop where
  valid : P.Valid
  trace : 0<P.d
  last : 0≤P.endTrace

theorem Good.ready (h : P.Good) (hf : P.first<0) : P.Ready :=
  ⟨h.valid,h.valid.case_one hf h.trace h.last⟩

theorem Good.increase (h : P.Good) (ht : P.v≤t) : (P.edit t).Good := by
  have hu : P.a≤(P.edit t).a := by
    change P.v+1-P.u-P.x*P.r≤t+1-P.u-P.x*P.r
    linarith only [ht]
  have ha := h.valid.2.1.trans_le hu
  have hb := mul_le_mul hu ht h.valid.2.bpos.le ha.le
  have hm : 4*P.a*P.v ≤ 4*(P.edit t).a*t := by linarith only [hb]
  refine ⟨⟨h.valid.1,ha,h.valid.2.2.trans_le hm⟩,h.trace,h.last.trans ?_⟩
  change P.a-P.u+(P.x/2+P.C)*P.d≤(P.edit t).a-P.u+(P.x/2+P.C)*P.d
  linarith only [hu]

theorem Good.raise (h : P.Good) (hf : P.first<0) (hn : P.slope≤0) (ht : P.v≤t)
    (hr : P.Carry f) : (P.edit t).first<0 ∧ (P.edit t).Carry f := by
  have he (u) (hu : P.v≤u) : (P.edit u).first<0 := by
    rw [edit_first]
    linarith only [hf,mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hu)]
  refine ⟨he t ht,?_⟩
  have hc : Continuous P.edit := by unfold edit;fun_prop
  exact (carry_line isPreconnected_Icc hc.continuousOn
    (fun u hu => (h.increase hu.1).ready (he _ hu.1)) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)).mp hr

def slide (P : Base) (u t : ℝ) : Base := (P.1,(t,u))

theorem Good.large (h : P.Good) (hr : P.r<0) : ∃ u≥P.v, ∀ t∈Icc P.r 0,(P.slide u t).Good := by
  let H := fun t : ℝ => (P.x+t-t*P.u)^2
  have hc : Continuous H := by unfold H;fun_prop
  obtain ⟨b,hb⟩ := (isCompact_Icc (a:=P.r) (b:=0)).bddAbove_image hc.continuousOn
  obtain ⟨u,hh⟩ := exists_gt (max P.v (max (2*P.u+1) (b+1)))
  have hu := (le_max_left ..).trans_lt hh
  have hu' := (le_max_right ..).trans_lt hh
  have h₁ := (le_max_left ..).trans_lt hu'
  have h₂ := (le_max_right ..).trans_lt hu'
  have hx : 0<P.x := by have he := h.trace;unfold d at he;linarith only [he,hr]
  have hpos := h.valid.pos
  have hv : 0<u := by linarith only [h₁,hpos]
  refine ⟨u,hu.le,?_⟩
  intro t ht
  let Q := P.slide u t
  have ha : P.u+1<Q.a := by
    change P.u+1<u+1-P.u-P.x*t
    linarith only [h₁,mul_nonpos_of_nonneg_of_nonpos hx.le ht.2]
  have hd : 0<Q.d := by
    change 0<P.x+t
    have he := h.trace
    unfold d at he
    linarith only [he,ht.1]
  refine ⟨⟨h.valid.1,show 0<Q.a by linarith only [ha,hpos],?_⟩,hd,?_⟩
  · change H t<4*Q.a*u
    have hh := hb (mem_image_of_mem _ ht)
    have hw := mul_lt_mul_of_pos_right (show 1<4*Q.a by linarith only [ha,hpos]) hv
    linarith only [hh,hw,h₂]
  change 0≤Q.a-P.u+(P.x/2+P.C)*Q.d
  have hh := mul_pos (show 0<P.x/2+P.C by linarith only [hx,P.positive]) hd
  linarith only [hh,ha]

theorem Good.exit (h : P.Good) (hf : P.first<0) (hr : P.Carry f) :
    ∃ (F : ℝ → Base) (a b : ℝ), Continuous F ∧ a≤b ∧ (F a).first<0 ∧ (F a).Carry f ∧
      0≤(F b).first ∧ ∀ u∈Icc a b,(F u).Good := by
  rcases h.valid.ends h.trace hf.le with he|he
  · let t := P.v-P.first/P.slope
    have ht : P.v≤t := by unfold t;linarith only [div_neg_of_neg_of_pos hf he.2]
    have hh : (P.edit t).first=0 := by
      rw [edit_first];unfold t;have hs := he.2.ne';field_simp;ring
    exact ⟨P.edit,P.v,t,by unfold edit;fun_prop,ht,hf,hr,hh.ge,fun u hu => h.increase hu.1⟩
  obtain ⟨u,hu,hU⟩ := h.large he.1
  obtain ⟨hn,hc⟩ := h.raise hf he.2.le hu hr
  have ht := hU _ (right_mem_Icc.mpr he.1.le)
  have hh : 0≤(P.slide u 0).first := by
    have he : (P.slide u 0).first=(P.slide u 0).d*(1+(P.slide u 0).v) := by
      unfold first slide d SecWeak.E x Base.u v r;ring
    rw [he]
    exact (mul_pos ht.trace (by linarith only [ht.valid.2.bpos])).le
  exact ⟨P.slide u,P.r,0,by unfold slide;fun_prop,he.1.le,hn,hc,hh,hU⟩

end Chambers.SecPair.Base
