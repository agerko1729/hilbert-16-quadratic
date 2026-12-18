import BendScore261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Well
open Chambers.Affine
variable {X : Type*} [TopologicalSpace X] {v : X → Well} {t : X → ℝ}

structure Family (v : X → Well) : Prop where
  p : Continuous (fun x => (v x).p)
  a : Continuous (fun x => (v x).a)
  b : Continuous (fun x => (v x).b)
  c : Continuous (fun x => (v x).c)
  g : Continuous (fun x => (v x).g)
theorem Family.seed (h : Family v) : Continuous (fun x => (v x).seed) := by
  obtain ⟨hp,ha,hb,hc,hg⟩ := h
  unfold Well.seed T A;fun_prop

theorem Family.varies (h : Family v) (ht : Continuous t) (hB : ∀x,(v x).Base)
    (hn : ∀x,(t x)^2<(v x).width) : Spoke.Route.Varies (fun x => Route (hB x) (hn x)) := by
  let L := fun x => (v x).twin (t x)
  obtain ⟨hp,ha,hb,hc,hg⟩ := h
  have hu : Continuous (fun x => (v x).step) := by
    exact (continuous_const.add hb).div (continuous_const.mul hb)
      (fun x => (mul_pos (by norm_num) (hB x).left).ne')
  have hv : Continuous (fun x => (v x).tail (t x)) := by unfold tail;fun_prop
  have hk : Continuous (fun x => (v x).sideGap) := by unfold sideGap;fun_prop
  have hr : Continuous (fun x => (L x).ρ) :=
    continuous_const.sub (((ha.sub continuous_const).mul (continuous_const.add hc)).div
      (hk.mul hu) (fun x => (mul_pos (hB x).sideGap (hB x).step).ne'))
  have hm : Continuous (fun x => (L x).μ) :=
    (hg.neg.mul (hv.add ((ha.mul hb).mul hc))).div hk (fun x => (hB x).sideGap.ne')
  have hV : Continuous (fun x => (L x).v) := hu
  have hG : Continuous (fun x => (L x).g) := ((hu.mul hp).mul hb).mul hk
  have hC : Continuous (fun x => (L x).c) := by unfold L twin;dsimp only;fun_prop
  have hβ : Continuous (fun x => (L x).β) := by unfold L twin A;dsimp only;fun_prop
  have htop : Continuous (fun x => (L x).cap) := by unfold Twin.Pair.cap Twin.Pair.disc;fun_prop
  intro x s hs
  have hf : Continuous (fun x => (L x).form (s-(L x).β)) := by
    apply continuous_pi;intro i;fin_cases i <;>simp [Twin.Pair.form] <;>fun_prop
  have hf' : Continuous (fun x => (L x).turn s) := change_cont continuous_const continuous_const hf
    (by intro x;rw [Twin.Pair.direct];exact one_ne_zero)
  exact ⟨(htop.continuousAt.eventually_const_lt hs.2).mono (fun _ hh => ⟨hs.1,hh⟩),hf'.continuousAt⟩

theorem Family.link (h : Family v) (hh : ∀x,(v x).Prime) {x y : X} {f : Coeff}
    (hw : IsPreconnected (univ : Set X)) (hf : (hh x).route.Chooses f) : (hh y).route.Chooses f :=
  Spoke.Route.Chooses.transfer (φ:=fun x => (hh x).route) hf
    (h.varies h.seed (fun x => (hh x).toBase) (fun x => (hh x).gap))
    hw (fun x _ => (hh x).works) (mem_univ x) (mem_univ y)

end Chambers.Flank.Well