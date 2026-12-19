import InletTest261
import SpokeStrict261

/-! Strict comparison when a shear adds a multiple of the
    transverse field component to the first component. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
open Spoke (diff slip slip_zero motion swung changeD change_vel Wind In Out)
def Shift (g f:Coeff) (t:ℝ):=∀p:Plane,vel f p=((vel g p).1+t*(vel g p).2,(vel g p).2)
def Tall (f:Coeff) (K:Set Plane):=∀p∈K,0<f 7+2*f 9*p.1+f 10*p.2
theorem Shift.forward (h:Shift g f t) (p:Plane):wedge (vel f p) (vel g p)=t*(vel g p).2^2:=by
  rw [h];unfold wedge;ring
theorem rule (he:Shift g f t) (s:ℝ) (p:Plane):
    wedge (vel f (slip (t*s) p)) (vel (swung (t*s) g) (slip (t*s) p))=
      t*((vel g p).2^2-s*changeD f g (t*s) p):=by
  rw [motion,changeD,change_vel]
  have hh:=he.forward p
  simp only [wedge,slip,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at hh ⊢
  linear_combination hh
theorem raise (r:Tall f K) (h:Guard g K) (hr:RegularRim g K):
    ∀ᶠ s in 𝓝[>] (0:ℝ),∀ p∈rim K,0<(vel g p).2^2-s*changeD f g (t*s) p:=by
  let R(z:ℝ×Plane):=changeD f g (t*z.1) z.2
  have hd:Continuous R:=by unfold R changeD diff vel hom slip wedge;fun_prop
  have hv:∀ᶠ s in 𝓝 (0:ℝ),∀ p∈rim K,0<s → 0<(vel g p).2^2-s*R (s,p):=by
    apply h.compact_rim.eventually_forall_of_forall_eventually
    intro p hu
    by_cases hy:(vel g p).2=0
    · have hi:=hr.strict h (Guard.rim_closure hu) (h.nonzero hu.1)
      have hn:p.2*(vel g p).1<0:=by simpa [spin,wedge,hy] using hi
      have hj:R (0,p)<0:=by
        simp only [R,changeD,mul_zero,slip_zero,diff,hy,zero_mul,wedge,zero_sub,neg_neg,add_zero]
        linarith only [mul_neg_of_neg_of_pos hn (r _ hu.1)]
      filter_upwards [hd.continuousAt.eventually_lt_const hj] with z hh hs
      exact sub_pos.mpr ((mul_neg_of_pos_of_neg hs hh).trans_le (sq_nonneg _))
    have hc:Continuous (fun z:ℝ×Plane=>(vel g z.2).2^2-z.1*R z):=by unfold vel hom;fun_prop
    have hh:0<(vel g p).2^2-0*R (0,p):=by rw [zero_mul,sub_zero];exact sq_pos_of_ne_zero hy
    exact ((hc.continuousAt (x:=(0,p))).eventually_const_lt hh).mono fun _ hz _=>hz
  filter_upwards [hv.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs ht p hp
  exact hs _ hp ht
theorem wind (h:Guard g K) (hr:RegularRim g K) (he:Shift g f t) (ht:t≠0):Wind t f K:=by
  intro p hp hn a ha
  have hb:=hr.strict h hp hn
  have hh:=he.forward p
  have hy:(vel g p).2≠0:=by
    intro hy
    have hc:vel f p=vel g p:=by rw [he,hy,mul_zero,add_zero];exact Prod.ext rfl hy.symm
    rw [spin,←hc,ha,wedge_scale₂,wedge_fixed,mul_zero] at hb
    exact lt_irrefl _ hb
  rw [ha,wedge_scale₁] at hh
  have hi:(t*a)*spin g p=t^2*(vel g p).2^2:=by unfold spin;linear_combination t*hh
  exact pos_of_mul_pos_left (by rw [hi];positivity) hb.le
open Spoke (continuous_swing swing_zero holder fixed edge periodic slip_peg)
theorem strict (hf : Rotor f) (h : Guard g K) (hg : (field g).PeriodicOrbit K)
    (ha : FourCycles.Surrounds K 0) (hd : 0<det g 0) (hx : peg x∈rim K) (r : Tall f K)
    (he : Shift g f t) (ht : t≠0) : (0<t → Out f x) ∧ (t<0 → In f x) := by
  have hr := RegularRim.of_orbit hg
  let a := fun s => t*s
  have h₀ : Tendsto a (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := (show Continuous a by unfold a;fun_prop).tendsto 0
    rw [show a 0=0 from mul_zero _] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hs := ((continuous_swing f).tendsto (-0)).comp h₀.neg
  rw [neg_zero,swing_zero] at hs
  obtain ⟨s,h₁,h₂,h₃⟩ := ((raise (t:=t) r h hr).and ((h₀.eventually (holder h hg ha hd)).and
    (hs.eventually ((wind h hr he ht).near h hf ht)))).exists
  let u := a s
  have hW : Wind t f (Spoke.edge u K) := Wind.image (h₃ (fixed _ hf.base))
  have hy : peg x∈rim (Spoke.edge u K) := h₂.orbit_rim (periodic hg u) ⟨peg x,hx.1,slip_peg _ _⟩
  have hp : ∀q∈rim (Spoke.edge u K), 0<t*wedge (vel f q) (vel (swung u g) q) := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := hq.1
    rw [show u= t*s from rfl,rule he,←mul_assoc]
    exact mul_pos (mul_self_pos.mpr ht) (h₁ p (h.orbit_rim hg hp))
  constructor
  · intro ht
    exact ⟨_,_,h₂,hy,fun p he => pos_of_mul_pos_right (hp p he) ht.le,
      fun p he hn a ha => pos_of_mul_pos_right (hW p he hn a ha) ht.le⟩
  intro ht
  refine ⟨_,_,h₂,hy,?_,fun p he hn a ha => neg_of_mul_pos_right (hW p he hn a ha) ht.le⟩
  intro p he
  have hh := neg_of_mul_pos_right (hp p he) ht.le
  unfold wedge at hh ⊢
  linarith only [hh]

end Chambers.Sct.Inlet
