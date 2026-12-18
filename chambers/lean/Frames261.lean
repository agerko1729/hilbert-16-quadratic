import Interior261
import Scalar261

/-! Affine coordinates on the recurrent network, with the compactification
clock retained. Lines through a positive-index equilibrium with identically
zero normal velocity cannot contain a track of a finite circuit. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Network
open Chambers.Affine

variable {f : Coeff} (N : Network f)
structure Chart (g : Coeff) (G : Space → Plane) : Prop where
  pos : N.Interior
  cont : ∀ p ∈ N.support, ContinuousAt G p
  knot : ∀ p ∈ N.knots, vel g (G p) = 0 ∧ det g (G p) < 0
  move : ∀ a b z, N.Track a b z → ∀ t, vel g (G (z t)) ≠ 0
  ode : ∀ a b z, N.Track a b z → ∀ t,
    HasDerivAt (G ∘ z) ((z t).2 • vel g (G (z t))) t

theorem chart (h : N.Interior) : N.Chart f affine := by
  refine ⟨h,?_,?_,fun _ _ _ e t => e.orbit.affine_moving (h _ (N.track_mem e t)).ne',
    fun _ _ _ e t => e.orbit.affine_rate (h _ (N.track_mem e t)).ne'⟩
  · intro p hp
    have hw := (h _ hp).ne'
    unfold affine; fun_prop
  intro p hp
  have hw := (h _ (N.knot_mem hp)).ne'
  have hs := N.isSaddle hp
  exact ⟨(finite_zero hw hs.2.1).2,(hs.2.2.resolve_right fun h => hw h.1).2⟩

namespace Chart
variable {N} {g : Coeff} {G : Space → Plane} (C : N.Chart g G)
  {a b : Space} {z : ℝ → Space}
include C

theorem X (e : N.Track a b z) (t : ℝ) :
    HasDerivAt (fun t => (G (z t)).1) ((z t).2*(vel g (G (z t))).1) t := by
  simpa using (C.ode _ _ _ e t).hasFDerivAt.fst.hasDerivAt

theorem Y (e : N.Track a b z) (t : ℝ) :
    HasDerivAt (fun t => (G (z t)).2) ((z t).2*(vel g (G (z t))).2) t := by
  simpa using (C.ode _ _ _ e t).hasFDerivAt.snd.hasDerivAt

theorem push {M : Matrix2} {u : Plane} {k : Coeff} (h : Pushes M u g k) :
    N.Chart k (fun p => act M (G p)+u) := by
  refine ⟨C.pos,?_,?_,?_,?_⟩
  · intro p hp
    have hc := C.cont p hp
    unfold act
    fun_prop
  · intro p hp
    obtain ⟨hv,hd⟩ := C.knot p hp
    rw [h.forward,hv,act_zero,(h.eigenvalues _).2]
    exact ⟨rfl,hd⟩
  · intro i j z e t
    rw [h.forward]
    exact h.act_ne (C.move _ _ _ e t)
  intro i j z e t
  rw [h.forward,←act_scale]
  have hx := C.X e t
  have hy := C.Y e t
  exact (((hx.const_mul M.1.1).add (hy.const_mul M.2.1)).prodMk
    ((hx.const_mul M.1.2).add (hy.const_mul M.2.2))).add_const u

theorem avoids {p : Plane} (hp : vel g p = 0) (hd : 0 ≤ det g p) {q : Space}
    (hq : q ∈ N.support) : G q ≠ p := by
  rcases hq with hq|⟨a,b,z,e,t,rfl⟩
  · intro he
    exact (he ▸ (C.knot _ hq).2).not_ge hd
  intro he
  exact C.move _ _ _ e t (he ▸ hp)

omit C in
theorem constants {g : Coeff} (h : vel g 0 = 0) : g 0 = 0 ∧ g 6 = 0 := by
  simpa [vel,hom,Prod.ext_iff] using h

private theorem invariant (h : vel g 0 = 0) (ha : g 7 = 0) (hb : g 9 = 0) :
    N.Invariant (fun p => (G p).2)
      (fun p => p.2*(g 8+g 10*(G p).1+g 11*(G p).2)) := by
  have hy (p : Plane) : (vel g p).2 = (g 8+g 10*p.1+g 11*p.2)*p.2 := by
    simp [vel,hom,(constants h).2,ha,hb]; ring
  have hc (p : Space) (hp : p ∈ N.support) :
      ContinuousAt (fun p => p.2*(g 8+g 10*(G p).1+g 11*(G p).2)) p := by
    have hG := C.cont p hp
    fun_prop
  refine ⟨fun p hp => (C.cont p (N.knot_mem hp)).snd,
    fun p hp => hc p (N.knot_mem hp),?_,?_,?_⟩
  · intro a b z e
    exact continuous_iff_continuousAt.mpr fun t =>
      (hc _ (N.track_mem e t)).comp (e.orbit.ode t).continuousAt
  · intro a b z e t
    exact (C.Y e t).congr_deriv (by rw [hy,mul_assoc])
  intro a ha' hw
  refine mul_ne_zero (C.pos a (N.knot_mem ha')).ne' ?_
  have he := (C.knot _ ha').2
  simp only [det,hw,ha,hb,mul_zero,zero_mul,add_zero,sub_zero] at he
  simpa [hw] using right_ne_zero_of_mul he.ne

theorem horizontal (h : vel g 0 = 0) (hd : 0 < det g 0) (ha : g 7 = 0) (hb : g 9 = 0) :
    N.Sided (fun p => (G p).2) := by
  apply (C.invariant h ha hb).sided
  intro a b z e ht
  have hl := (C.cont _ (N.knot_mem e.left)).tendsto.comp e.start
  have hr := (C.cont _ (N.knot_mem e.right)).tendsto.comp e.stop
  have he : (fun t => (G (z t)).2) = fun _ => (0:ℝ) := funext ht
  have hla : (G a).2 = 0 := tendsto_nhds_unique (continuous_snd.continuousAt.tendsto.comp hl) (by
    change Tendsto (fun t => (G (z t)).2) _ _
    rw [he]; exact tendsto_const_nhds)
  have hrb : (G b).2 = 0 := tendsto_nhds_unique (continuous_snd.continuousAt.tendsto.comp hr) (by
    change Tendsto (fun t => (G (z t)).2) _ _
    rw [he]; exact tendsto_const_nhds)
  have hz (p : Space) (hp : p ∈ N.knots) (hw : (G p).2 = 0) :
      g 1+g 3*(G p).1 = 0 := by
    have hn : (G p).1 ≠ 0 := fun he => C.avoids h hd.le (N.knot_mem hp) (Prod.ext he hw)
    have he := congrArg Prod.fst (C.knot _ hp).1
    simp [vel,hom,(constants h).1,hw] at he
    exact (mul_eq_zero.mp (show (G p).1*(g 1+g 3*(G p).1) = 0 by
      linear_combination he)).resolve_left hn
  have h₁ := hz _ e.left hla
  have h₂ := hz _ e.right hrb
  have h₃ : g 3 ≠ 0 := by
    intro h₃
    simp [h₃] at h₁
    simp [det,h₁,ha] at hd
  have hh : (G b).1 = (G a).1 := mul_left_cancel₀ h₃ (by linarith only [h₁,h₂])
  let u := fun t => (G (z t)).1-(G a).1
  apply Barrier.cannot_return (u := u)
  · right
    constructor
    · simpa [u] using ((continuous_fst.continuousAt.tendsto.comp hl).sub_const (G a).1).pow 2
    · simpa [u,hh] using ((continuous_fst.continuousAt.tendsto.comp hr).sub_const (G a).1).pow 2
  intro t
  have hd' : HasDerivAt u ((z t).2*(vel g (G (z t))).1) t :=
    (C.X e t).sub_const _
  rw [hd'.deriv]
  refine mul_ne_zero (C.pos _ (N.track_mem e t)).ne' (fun he => C.move _ _ _ e t (Prod.ext he ?_))
  simp [vel,hom,(constants h).2,ha,hb,ht t]

end Chart
end Chambers.Network