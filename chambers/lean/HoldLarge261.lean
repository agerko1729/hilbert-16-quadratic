import HoldSmall261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Rich
variable {P:Base} {r:ℝ}
theorem Outer.high (h:Outer P r): 0<leadResultant P.W := by
  have hh:P.h=P.d-r*u P r := by
    have hr:=h.root
    unfold Base.cubic at hr
    unfold u w;linear_combination hr
  have hx:leadResultant P.W=w P r*((P.a-1+m P r*r)^2+Rich.surplus P r*r^2) := by
    simp [leadResultant,Binary.resultant,Base.W,SecWeak.S,hh,Rich.surplus,u,m,w];ring
  have hp:0<leadResultant P.W := by
    rw [hx];exact mul_pos h.width (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h.surplus (sq_pos_of_ne_zero h.slope)))
  exact hp
end Chambers.Sct.Rich
namespace Chambers.Sct.Hold
open Wheel Lift
def line (t:ℝ) (p:Plane):= t*p.1-p.2
def rangeGap (P:Base) (t:ℝ):=4*(P.b+t*(P.h-P.d))-((1-P.a)*t-P.d)^2
variable {P:Base} {t:ℝ}
theorem line_choice (hh:0<leadResultant P.W):∃t,0<rangeGap P t := by
  let A:=1-P.a
  let C:=P.h-P.d
  have he:leadResultant P.W=C^2+A*P.d*C+A^2*P.b:=by
    simp [leadResultant,Binary.resultant,Base.W,SecWeak.S,A,C];ring
  rw [he] at hh
  by_cases ha:A=0
  · have hn:C≠0:=by intro e;simp [ha,e] at hh
    refine ⟨(1+P.d^2-P.b)/C,?_⟩
    change 0<4*(P.b+_*C)-(A*_-P.d)^2
    rw [ha,div_mul_cancel₀ _ hn]
    nlinarith only [sq_nonneg P.d]
  let t:=(A*P.d+2*C)/A^2
  have he:A^2*rangeGap P t=4*(C^2+A*P.d*C+A^2*P.b):=by
    change A^2*(4*(P.b+t*C)-(A*t-P.d)^2)=_
    unfold t;field_simp;ring
  exact ⟨t,pos_of_mul_pos_right (he.symm ▸ mul_pos (by norm_num) hh) (sq_nonneg _)⟩

theorem line_high (h:0<rangeGap P t) {p:Plane} (hn:p≠0):0<line t (hom P.W p 0):=by
  have he:4*line t (hom P.W p 0)=(2*p.1+((1-P.a)*t-P.d)*p.2)^2+rangeGap P t*p.2^2 := by
    simp [line,hom,Base.W,SecWeak.S,rangeGap];ring
  apply pos_of_mul_pos_right (a:=(4:ℝ)) _ (by norm_num)
  rw [he]
  by_cases hy:p.2=0
  · have hx:p.1≠0:=fun e=>hn (Prod.ext e hy)
    rw [hy];simp;positivity
  positivity

theorem ceiling (h:0<rangeGap P t):∃b:ℝ,∀ᶠ Q in 𝓝 P,∀p:Plane,line t (vel Q.W p)=0 → |line t p|≤b:=by
  have hc : ∀ᶠ u:Base×ℝ in 𝓝 (P,0),∀x∈disk,line t (hom u.1.W x.1 x.2)=0 → u.2*|line t x.1|<x.2:=by
    apply disk_compact.eventually_forall_of_forall_eventually
    intro x hx
    rcases hx.2.eq_or_lt with he|he
    · have hn : x.1≠0 := by intro e;have hh:=hx.1;simp [e,←he] at hh
      have hj:Continuous (fun z:(Base×ℝ)×Space=>line t (hom z.1.1.W z.2.1 z.2.2)):=by
        have:=Base.contW;unfold line hom;fun_prop
      have hf:line t (hom P.W x.1 x.2)≠0:=by rw [←he];exact (line_high h hn).ne'
      exact ((hj.continuousAt (x:=((P,0),x))).eventually_ne hf).mono fun _ h e=>(h e).elim
    have hj:Continuous (fun z:(Base×ℝ)×Space=>z.1.2*|line t z.2.1|):=by unfold line;fun_prop
    have hh:0*|line t x.1|<x.2:=by rwa [zero_mul]
    exact ((hj.continuousAt (x:=((P,0),x))).eventually_lt continuousAt_snd.snd hh).mono fun _ h _=>h
  rw [nhds_prod_eq] at hc
  obtain ⟨A,hA,B,hB,hab⟩:=eventually_prod_iff.mp hc
  have hh:∀ᶠ s in 𝓝[>] (0:ℝ),0<s:=self_mem_nhdsWithin
  obtain ⟨s,hs,hb⟩:=(hh.and (hB.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨1/s,?_⟩
  filter_upwards [hA] with Q ha p hp
  have hz:line t (hom Q.W (up p).1 (up p).2)=0:=by
    rw [Lift.spec]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    unfold line vel hom at hp
    unfold line hom
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (Lift.speed p)⁻¹^2*hp
  have hv:s*|line t (up p).1|<(up p).2:=hab ha hb _ (up_disk p) hz
  have he:line t (up p).1=(up p).2*line t p:=by rw [Lift.spec];simp [line];ring
  rw [he,abs_mul,abs_of_pos (up_pos p)] at hv
  exact (le_div_iff₀ hs).mpr (le_of_mul_le_mul_left (by linarith only [hv]) (up_pos p))
end Chambers.Sct.Hold