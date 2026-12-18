import StressHorizontal261
/-! At a maximum of any affine coordinate on a closed
radial disk, the field is tangent to the support line. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open Chambers.Affine Wheel
variable {f : Coeff} {K : Set Plane} {P : SecPair.Base} {r c : ℝ}
def xi (r : ℝ) (p : Plane) := p.1-r*p.2
def Candidate (f : Coeff) (K : Set Plane) :=
  Guard f K ∧ ∀p∈closure (inner K),vel f p=0 → p=0 ∨ p=Wheel.peg 1

theorem cannot_max (g : Guard f K) {p : Plane} (hp : p∈inner K)
    (hh : ∀q∈inner K,xi r q≤xi r p) : False := by
  let A := fun t : ℝ => (p.1+t,p.2)
  have hc : Continuous A := by unfold A;fun_prop
  have he : A 0=p := by simp [A]
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), A t∈inner K :=
    (hc.continuousAt.eventually_mem ((inner_open g.finiteSize.isClosed).mem_nhds (he.symm ▸ hp))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hu⟩ := (ht.and eventually_mem_nhdsWithin).exists
  have hs := hh _ ht
  unfold xi A at hs
  linarith only [hs,show 0<t from hu]

theorem maximum (g : Guard f K) (r : ℝ) : ∃p∈closure (inner K),
    (∀q∈closure (inner K),xi r q≤xi r p) ∧ xi r (vel f p)=0 := by
  obtain ⟨p,hp,hh⟩ := g.compact_inner.exists_isMaxOn ⟨0,subset_closure g.origin⟩
    (show Continuous (xi r) by unfold xi;fun_prop).continuousOn
  refine ⟨p,hp,fun _ h=>hh h,?_⟩
  have hf := (g.closure_cases hp).resolve_left (fun h=>cannot_max g h (fun _ h=>hh (subset_closure h)))
  by_contra hn
  let v := xi r (vel f p) • (r,(1:ℝ))
  let x := fun u:ℝ => p+u • v
  have he : x 0=p := by simp [x]
  have hd : HasDerivAt x v 0 := by simpa [x] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p)
  have hv : 0<wedge (vel f (x 0)) v := by
    rw [he,show wedge (vel f p) v=(xi r (vel f p))^2 by simp [v,wedge,xi];ring]
    exact sq_pos_of_ne_zero hn
  obtain ⟨u,hu⟩ := (g.curve_future hd (he.symm ▸ hf) hv).exists
  have hu' : xi r (x u)=xi r p := by simp [xi,x,v];ring
  exact cannot_max g hu (fun _ h=>(hh (subset_closure h)).trans_eq hu'.symm)

def width (P : SecPair.Base) := 1+P.r^2-landing P
theorem width_pos (w : Lobe P) : 0<width P := by
  unfold width landing
  nlinarith only [w.definite,w.radial,sq_nonneg (2*P.r-P.x)]
def cap (P : SecPair.Base) (c : ℝ) := 1+Inject.land P c/width P

theorem slope (w : Lobe P) (p : Plane) :
    xi P.r (vel (Inject.boost P c) p)= P.r*(xi P.r p)*(xi P.r p-1)+
      (width P)*(xi P.r p-cap P c)*p.2 := by
  rw [show width P*(xi P.r p-cap P c)=width P*(xi P.r p-1)-Inject.land P c by
    unfold cap;field_simp [(width_pos w).ne'];ring]
  simp [xi,width,Inject.boost,Inject.land,landing,vel,hom,SecPair.Base.d]
  rw [Inject.vval P];ring

theorem Candidate.box (h : Candidate (Inject.boost P c) K)
    (w : Lobe P) (hr : P.r<0) (hl : 0<Inject.land P c) :
    ∀p∈closure (inner K),p.1≤1 ∧ xi P.r p≤1 := by
  have hi : SpinL.clear (Inject.boost P c) K (1-P.a) (P.u*P.r) := by
    intro p hp he
    have hx : (vel (Inject.boost P c) p).1=0 := by
      rw [Inject.component,show Inject.factor P p=0 from he,mul_zero]
    have hy : (vel (Inject.boost P c) p).2≠0 := by
      intro hy
      rcases h.2 _ hp (Prod.ext hx hy) with rfl|rfl
      · simp [SpinL.ht] at he
      simp [SpinL.ht,Wheel.peg,w.peg.ne'] at he
    unfold wedge;rw [hx];simp [hy,w.up.ne',hr.ne]
  have hs := hi.support (by linarith only [w.up,w.radial]) h.1
  have hx : ∀p∈closure (inner K),p.1≤1 := by
    obtain ⟨p,hp,hm,he⟩ := maximum h.1 0
    simp only [xi,zero_mul,sub_zero] at hm he
    rw [Inject.component] at he
    have hy := neg_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (hs _ hp).ne')
    have hu := h.1.closed_spin hp
    rw [show spin (Inject.boost P c) p=p.1^2*(1-p.1) by simp [spin,vel,hom,wedge,Inject.boost,hy];ring] at hu
    have hu' : p.1≤1 := by
      by_contra! hn;exact (mul_neg_of_pos_of_neg (sq_pos_of_pos (zero_lt_one.trans hn)) (sub_neg.mpr hn)).not_ge hu
    exact fun _ hv=>(hm _ hv).trans hu'
  let t:=cap P c
  have ht : 1<t := lt_add_of_pos_right 1 (div_pos hl (width_pos w))
  have ht' := zero_lt_one.trans ht
  have hh (p : Plane) : SpinL.ht (1/t) (P.r/t) p=(t-xi P.r p)/t := by
    unfold xi SpinL.ht;field_simp;ring
  have hclear : SpinL.clear (Inject.boost P c) K (1/t) (P.r/t) := by
    intro p _ hp
    rw [hh,div_eq_zero_iff] at hp
    have he := (sub_eq_zero.mp (hp.resolve_right ht'.ne')).symm
    rw [show wedge (vel (Inject.boost P c) p) (P.r/t,1/t)=xi P.r (vel (Inject.boost P c) p)/t by unfold wedge xi;ring,
      slope w,he,show cap P c=t from rfl,sub_self,mul_zero,zero_mul,add_zero]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hr.ne ht'.ne') (sub_pos.mpr ht).ne') ht'.ne'
  obtain ⟨p,hp,hm,he⟩ := maximum h.1 P.r
  have hu := hclear.support (one_div_ne_zero ht'.ne') h.1 _ hp
  rw [hh,div_pos_iff_of_pos_right ht',sub_pos] at hu
  have hv : xi P.r p≤1 := by
    by_contra! hn
    have hy := pos_of_mul_neg_right (show P.r*p.2<0 by unfold xi at hn;linarith only [hn,hx p hp]) hr.le
    rw [slope w] at he
    exact (add_neg (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hr (zero_lt_one.trans hn)) (sub_pos.mpr hn))
      (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (width_pos w) (sub_neg.mpr hu)) hy)).ne he
  exact fun q hq=>⟨hx q hq,(hm q hq).trans hv⟩

end Chambers.Fence.Crowd.Stress
