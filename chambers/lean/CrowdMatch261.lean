import CrowdSwing261

/-! Matching reduced damping at equal signed potential
implies inward comparison throughout the transported slab. -/
open Set Function
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine
variable {w u : Binest.Data} {s : ℝ} {p : Plane}
def Match (w u : Binest.Data) := ∀v∈Ioo 0 w.X,∀r∈Ioo 0 u.X,theta u r=theta w v → damp u r≤damp w v
def jump (w u : Binest.Data) := state u ∘ lens w
def ratio (w u : Binest.Data) (z : Plane) := rhythm u (see u z)/rhythm w (see w z)
def error (w u : Binest.Data) (z : Plane) := H u (see u z)-ratio w u z*H w (see w z)
def rebound (w u : Binest.Data) (z : Plane) (s : ℝ) :=
  returned w (s*ratio w u z) (s*error w u z) (state w z)

namespace Roots
variable (h : Roots w) (g : Roots u)
include h
theorem see_cont (hp : p∈swingSet) : ContinuousAt (see w) p :=
  (h.inverse_cont (h.see_dom hp)).comp (f:=fun p:Plane=> -p.2*normH w)
    (continuousAt_snd.neg.mul continuousAt_const)
theorem response_eq (hp : p∈swingSet) (s : ℝ) :
    s • response u p = (s*ratio w u p) • response w p + (s*error w u p*p.1,0) := by
  have hr := (h.rate_pos (h.see_mem hp)).ne'
  ext <;> simp [response,swing,error,ratio] <;> field_simp <;> ring

include g
theorem jump_back (hp : p∈J w) : jump u w (jump w u p)=p := by
  simp only [jump,comp_apply,g.lens_state (h.lens_mem hp),h.state_lens hp]
theorem jump_cont (hp : p∈J w) : ContinuousAt (jump w u) p :=
  (g.state_cont (h.lens_mem hp)).comp (h.lens_cont hp)
def matching (hx : u.X=w.X) (ha : u.a=w.a) : Channel w where
  send := jump w u
  back := jump u w
  fw := fun p hp=>by
    have := g.state_mem (h.lens_mem hp)
    rw [J,hx] at this
    exact this
  bw := fun p hp=>h.state_mem (g.lens_mem (by rw [J,hx];exact hp))
  left := fun _ hp=>h.jump_back g hp
  right := fun _ hp=>g.jump_back h (by rw [J,hx];exact hp)
  forward := fun _ hp=>(h.jump_cont g hp).continuousWithinAt
  backward := fun _ hp=>(g.jump_cont h (by rw [J,hx];exact hp)).continuousWithinAt
  base := by rw [jump,comp_apply,h.lens_base,g.state_base,ha]

theorem near_rebound (hp : p∈swingSet) (s : ℝ) : ContinuousAt (uncurry (rebound w u)) (p,s) := by
  have hc (v : Binest.Data) (hv : Roots v) : ContinuousAt (rhythm v ∘ see v) p ∧ ContinuousAt (H v ∘ see v) p := by
    have ht := hv.see_mem hp
    have he : ContinuousAt (H v) (see v p) := by have := ht.1.ne';unfold H;fun_prop
    exact ⟨(hv.rhythm_cont ht).comp (hv.see_cont hp),he.comp (hv.see_cont hp)⟩
  have hq : ContinuousAt (ratio w u) p := ((hc u g).1.div (hc w h).1 (h.rate_pos (h.see_mem hp)).ne')
  have he : ContinuousAt (error w u) p := (hc u g).2.sub (hq.mul (hc w h).2)
  have ha : ContinuousAt raised (state w p) := by have := (h.high (h.state_mem hp)).ne';unfold raised;fun_prop
  have hs : ContinuousAt (vel (C w)) (state w p) := by unfold vel hom;fun_prop
  have h₀ : ContinuousAt (fun z : Plane × ℝ => z.1) (p,s) := continuousAt_fst
  have hv := (h.state_cont hp).comp_of_eq h₀ rfl
  exact ((continuousAt_snd.mul (hq.comp_of_eq h₀ rfl)).smul (hs.comp_of_eq hv rfl)).add
    (((continuousAt_snd.mul (he.comp_of_eq h₀ rfl)).mul (ha.comp_of_eq hv rfl)).prodMk continuousAt_const)

theorem favorable (hm : Match w u) (hp : p∈swingSet) : error w u p≤0 := by
  have hu := h.see_mem hp
  have hv := g.see_mem hp
  have he := hm _ hu _ hv ((g.see_theta hp).trans (h.see_theta hp).symm)
  rw [damp,damp,div_le_div_iff₀ (g.rate_pos hv) (h.rate_pos hu)] at he
  rw [error,sub_nonpos,ratio,div_mul_eq_mul_div,le_div_iff₀ (h.rate_pos hu)]
  linarith only [he]

theorem transport (hm : Match w u) (hx : u.X=w.X) (ha : u.a=w.a) (K : Set Plane) :
    (h.matching g hx ha).permits u K := by
  intro x v hv hv' hd
  let y := lens u ∘ x
  refine ⟨fun t=>rebound w u (y t) (v t),?_⟩
  intro t ht _
  have hp : x t∈J u := by rw [J,hx];exact ht
  have hq : y t∈swingSet := g.lens_mem hp
  have he := g.lens_d (hd t) hp
  have hc := he.continuousAt
  change HasDerivAt y (v t • response u (y t)) t at he
  rw [h.response_eq (u:=u) hq] at he
  have hh := h.state_d he hq
  have hs : ContinuousAt (fun t=>rebound w u (y t) (v t)) t :=
    (h.near_rebound g hq (v t)).comp (f:=fun t=>(y t,v t)) (hc.prodMk hv.continuousAt)
  refine ⟨hh,hs,?_⟩
  let p := state w (y t)
  have hy := h.high (h.state_mem hq)
  change 0≤wedge (vel (C w) p) (returned w (v t*ratio w u (y t)) (v t*error w u (y t)) p)
  have h₁ : (vel (C w) p).2=p.2*raised p := by rw [motion _ _ hy.ne']
  simp only [returned,wedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,h₁]
  have he' : v t*error w u (y t)≤0 := mul_nonpos_of_nonneg_of_nonpos (hv' t).le (h.favorable g hm hq)
  linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (show 0≤p.2 from hy.le) (sq_nonneg (raised p))) he']
end Roots
end Chambers.Fence.Crowd
