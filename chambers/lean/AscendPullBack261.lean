import AscendPullCone261
import AscendPullFence261

/-! At a first loss of the fourth cycle the opposite
graph has a closed slope bound. The differential
comparison gives a strict guard just before that loss. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin.Sky (Flight Fence slope)
open Bautin.Sky.Pull (V)
variable {p : Params} {x : ℝ} {f : ℝ → Base} {d : Base}

theorem before_pos {g : ℝ → ℝ} {z : ℝ} (hd : HasDerivAt g z x) (hh : z<0) (h₀ : g x=0) :
    ∀ᶠ t in 𝓝[<] x,0<g t := by
  have hder : 0<deriv (fun t => -g t) x := hd.fun_neg.deriv.trans_gt (neg_pos.mpr hh)
  have hv := eventually_nhdsWithin_sign_eq_of_deriv_pos hder
    (show -g x=0 by rw [h₀,neg_zero])
  filter_upwards [hv.filter_mono nhdsWithin_le_nhds,eventually_mem_nhdsWithin] with t ht hs
  exact neg_neg_iff_pos.mp (sign_eq_neg_one_iff.mp (ht.trans (sign_neg (sub_neg.mpr hs))))

theorem before_guard (hd : HasDerivAt f d x) (hp : LargerSide (fit p (f x)))
    (hs : forward (fit p (f x)) d) (u : Flight (fit p (f x)).flipped) (hu : u.firstValue≤slope u.b) :
    ∀ᶠ t in 𝓝[<] x, LargerSide (fit p (f t)) → Nonempty (Fence (fit p (f t)).flipped) := by
  let r := fit p (f x)
  let F := fun t => base (fit p (f t)).flipped
  let a := r.direction.A
  let b := 1/r.A^2
  let D := turned r d
  let c := fun t => -((F t).1-(F x).1)/a
  have ha : 0<a := hs.1
  have hA : 0<r.A := hp.pos
  have hb : 0<b := by unfold b;positivity
  have hfd : HasDerivAt F (b • D) x := flip_rate hA hd
  have hc : HasDerivAt c (b*d.1/a) x := by
    have hi : HasDerivAt (fun t => (F t).1) (b*(-d.1)) x := hfd.fst
    simpa [c] using ((hi.sub_const (F x).1).fun_neg.div_const a)
  have h₀ : c x=0 := by simp [c]
  have hn := before_pos hc.fun_neg (neg_neg_of_pos (div_pos (mul_pos hb hs.2.1) ha)) (by simp [h₀])
  obtain ⟨M,_,hM⟩ := Bautin.Sky.Pull.fence u hp hs.2.2.1.le hu
  have step (K y z : ℝ) (g : ℝ → ℝ) (hg : HasDerivAt g (b*y) x) (he : a*y<d.1*z) :
      ∀ᶠ t in 𝓝[<] x, g x+c t*z+(c t)^2*K<g t := by
    have hr : b*y-b*d.1/a*z<0 := by
      have he' : y<d.1*z/a := (lt_div_iff₀ ha).mpr (by linarith only [he])
      exact sub_neg.mpr ((mul_lt_mul_of_pos_left he' hb).trans_eq (by ring))
    have hv := (hg.sub_const (g x)).fun_sub ((hc.mul_const z).fun_add ((hc.fun_pow 2).mul_const K))
    simp only [h₀,zero_pow (by norm_num : (1:ℕ)≠0),Nat.reduceSub,mul_zero,zero_mul,add_zero] at hv
    have hs := before_pos hv hr (by simp [h₀])
    filter_upwards [hs] with t ht
    linarith only [ht]
  have he := step 0 D.2.1 (V r).2.1 _ hfd.snd.fst hs.2.2.2.1
  have hj := step M D.2.2 (V r).2.2 _ hfd.snd.snd hs.2.2.2.2
  filter_upwards [hn,he,hj] with t ht he hj h
  apply hM (c t) (neg_pos.mp ht) _ h.mirror rfl rfl _ _ hj
  · change (F t).1=(F x).1+c t*(-a)
    unfold c;field_simp;ring
  rw [mul_zero,add_zero] at he
  exact he.le

end Chambers.Ascend