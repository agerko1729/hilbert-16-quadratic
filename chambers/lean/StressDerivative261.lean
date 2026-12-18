import StressBend261
/-! The directional derivative of the square-root
coordinate change along any test field. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress.Step
open Chambers.Affine Wheel
variable {s : Step} {z : Plane} {a : ℝ}
theorem hot.radicand (h : s.hot a z) : 0<1-2*s.t*s.E z := Real.sqrt_pos.mp h.2.1
theorem hot.derivative (h : s.hot a z) (ha : 0<a) :
    ∃M : Plane→L[ℝ] Plane,HasFDerivAt (s.bend a) M z ∧ ∀w,M w=s.motion z w := by
  have hl := (h.pos ha).ne'
  have hn := h.2.1.ne'
  have hu:=h.radicand.ne'
  have hd : DifferentiableAt ℝ s.move z := by
    unfold move N E Diff.m l at *
    fun_prop (disch:=assumption)
  refine ⟨_,h.agrees.hasFDerivAt_iff.mpr hd.hasFDerivAt,?_⟩
  intro w
  let g := fun t : ℝ=> z+t • w
  have he : g 0=z := by simp [g]
  have hh : HasDerivAt g w 0 := by simpa [g] using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z)
  have hs : HasFDerivAt s.move (fderiv ℝ s.move z) (g 0) := by rw [he];exact hd.hasFDerivAt
  have hx : HasDerivAt (fun t=>(g t).1) w.1 0 := hh.fst
  have hy : HasDerivAt (fun t=>(g t).2) w.2 0 := hh.snd
  have hL : HasDerivAt (s.l ∘ g) (-s.A*w.1-s.b*w.2) 0 := by
    apply (((hx.const_mul s.A).const_sub 1).sub (hy.const_mul s.b)).congr_deriv;ring
  have hm : HasDerivAt (s.v.m ∘ g) (s.v.H*w.1+s.v.W*w.2) 0 := (hx.const_mul _).add (hy.const_mul _)
  have hE : HasDerivAt (s.E ∘ g) ((s.X z*w.1+s.Y z*w.2)/s.l z) 0 := by
    apply (hm.div hL (by simpa only [Function.comp_apply,he] using hl)).congr_deriv
    simp only [Function.comp_apply,he,X,Y,E]
    field_simp;ring
  have hN : HasDerivAt (s.N ∘ g) (-s.t*(s.X z*w.1+s.Y z*w.2)/(s.l z*s.N z)) 0 := by
    apply (((hE.const_mul (2*s.t)).const_sub 1).sqrt (by simpa [he] using hu)).congr_deriv
    simp only [Function.comp_apply,he,N] at *
    field_simp
  have hv : HasDerivAt (s.move ∘ g) (s.motion z w) 0 := by
    apply (hx.prodMk (hy.mul hN)).congr_deriv
    simp only [Function.comp_apply,he,motion]
    congr 1;ring
  exact (hs.comp_hasDerivAt 0 hh).deriv.symm.trans hv.deriv

theorem hot.Ncont (h : s.hot a z) (ha : 0<a) : ContinuousAt s.N z := by
  have hl := (h.pos ha).ne'
  unfold N E l Diff.m at *;fun_prop (disch:=assumption)
theorem hot.motion_cont {Z : Type*} [TopologicalSpace Z] {p y : Z→Plane} {v : Z}
    (h : s.hot a (p v)) (ha : 0<a) (hp : ContinuousAt p v) (hy : ContinuousAt y v) :
    ContinuousAt (fun i=>s.motion (p i) (y i)) v := by
  have hl := (h.pos ha).ne'
  have hn := mul_ne_zero hl h.2.1.ne'
  have hv := (h.Ncont ha).comp hp
  unfold motion X Y E l Diff.m at *;fun_prop (disch:=assumption)
theorem hot.out_cont (h : s.hot a z) (ha : 0<a) : ContinuousAt s.out z := by
  have hl := (h.pos ha).ne'
  have hn := (add_pos one_pos h.2.1).ne'
  have hv := h.Ncont ha
  unfold out stress core tail j E u q l Diff.m at *;fun_prop (disch:=assumption)

variable {c : ℝ} {K : Set Plane}
structure Held (s : Step) (a c : ℝ) (K : Set Plane) : Prop where
  field : Candidate (Inject.boost s.P c) K
  base : Lobe s.P
  side : s.P.r<0
  reach : 0<Inject.land s.P c
  gain : 0≤c
  ahead : 0<s.t
  low : 0<a
  high : a<1
  good : s.useful a
theorem Held.box (k : s.Held a c K) (h : s.bend a z∈closure (inner K)) :
    z.1≤1 ∧ s.hot a z := by
  obtain ⟨hx,hy⟩:=k.field.box k.base k.side k.reach _ h
  exact ⟨hx,k.good.active k.low k.high hx hy⟩

def push (s : Step) (a c : ℝ) (p v : Plane) :=
  wedge (vel (Inject.boost s.P c) (s.bend a p)) (s.motion p v)
theorem hot.push_cont {Z : Type*} [TopologicalSpace Z] {p y : Z→Plane} {v : Z}
    (h : s.hot a (p v)) (ha : 0<a) (hp : ContinuousAt p v) (hy : ContinuousAt y v) :
    ContinuousAt (fun i=>s.push a c (p i) (y i)) v := by
  have hv:=h.motion_cont ha hp hy
  have hb:=(s.bend_cont ha).continuousAt.comp hp
  have hc : Continuous (fun p : Plane×Plane=>wedge (vel (Inject.boost s.P c) p.1) p.2) := by
    unfold wedge vel hom;fun_prop
  have ht:=(hc.tendsto (s.bend a (p v),s.motion (p v) (y v))).comp (hb.prodMk hv).tendsto
  simpa only [ContinuousAt,push,Function.comp_def] using ht

theorem push_add (s : Step) (a c t : ℝ) (p v w : Plane) :
    s.push a c p (v+t • w)=s.push a c p v+t*s.push a c p w := by
  simp [push,wedge,motion];ring
theorem Held.old (k : s.Held a c K) (h : s.bend a z∈closure (inner K)) :
    s.t*z.2^2*s.out z≤s.push a c z (s.w z) := by
  have he:=(k.box h).2
  have hu := s.turn z (he.pos k.low).ne' he.2.1
  have hm:=he.agrees.eq_of_nhds
  rw [←hu,push,hm,Inject.bare]
  rw [show wedge (vel (Inject.boost s.P c) (s.move z)) (s.motion z (s.w z))=
    wedge (vel (Inject.boost s.P 0) (s.move z)) (s.motion z (s.w z))+
    (1+s.P.u)*c*s.N z*s.u z*z.2^2 by simp [wedge,vel,hom,Inject.boost,move,motion,w];ring]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
    (add_pos one_pos k.base.up).le k.gain) he.2.1.le) he.2.2.1.le) (sq_nonneg _))
end Chambers.Fence.Crowd.Stress.Step
