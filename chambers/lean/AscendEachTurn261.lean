import AscendEachGlow261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles Confinement One.Stable Motion
open Bautin (model)
open Bautin.Sky (Pure Flight)
variable {p : Params} {x : U} {a : Base → Plane} {m : Plane} {s r : ℝ}

namespace Glow
open FlatSheet.Mark (pivot args')
variable (b : FlatSheet.Mark p) (H : Signed (field (model p)) (vertex p))

theorem turn (hz : Shelf.grade p=0) :
    col (T b H) (0,coast p.A) (pivot p)<0 := by
  let d := coast p.A
  let f : ℝ → Point := fun t:ℝ=>(0,L d (base p,t))
  have ho : f 0=pivot p := by simp [f,pivot]
  have hv : HasDerivAt f (0,d) 0 := (hasDerivAt_const 0 _).prodMk (L_rate _ _ 0)
  let g := fun t:ℝ=>(FlatSheet.line (FlatSheet.axis p) t, (0:ℝ))
  have hu : g 0=(FlatSheet.axis p,0) := by simp [g]
  have hg : DifferentiableAt ℝ g 0 := by unfold g FlatSheet.line;fun_prop
  let F := b.gap H
  have he : T b H ∘ f = (fun t=>2*FlatSheet.W F (g t)/C b H (f t)) := by
    funext t
    have ht : (args' p (f t)).1=g t := by ext <;> simp [args',FlatSheet.signs,f,d,L,coast,g,FlatSheet.line,FlatSheet.axis,base]
    simp only [Function.comp_apply,T,show (f t).1=0 from rfl,zero_mul,add_zero,B,FlatSheet.D,ht,C,F]
    ring
  obtain ⟨h₁,h₂⟩ := b.down_all H ((Shelf.grade_zero b.focus).mp hz)
  have hW : DifferentiableAt ℝ (FlatSheet.W F ∘ g) 0 := by
    have hs := (FlatSheet.W_smooth (b.smooth H) 1).differentiableAt (by norm_num)
    rw [←hu] at hs
    exact hs.comp 0 hg
  have hC := ((C_reg b H).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv ho.symm
  have hk : (C b H ∘ f) 0≠0 := by rw [Function.comp_apply,ho];exact (positive b H).ne'
  have hT := ((T_reg b H).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv ho.symm
  rw [he] at hT
  have hl := hT.unique ((hW.hasDerivAt.const_mul 2).fun_div hC hk)
  change FlatSheet.W F (FlatSheet.axis p,0)=0 at h₁
  simp only [Function.comp_apply,hu,ho,h₁,mul_zero,zero_mul,sub_zero] at hl
  change fderiv ℝ (T b H) (pivot p) (0,d)<0
  rw [hl]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) h₂)
    (positive b H)) (sq_pos_of_pos (positive b H))

theorem less {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {o : E} {G : E × ℝ → ℝ}
    (h : ContDiffAt ℝ 1 G (o,0)) (hd : deriv (fun t=>G (o,t)) 0<0) :
    ∀ᶠ z in 𝓝 (o,(0:ℝ)),0<z.2 → G z<G (z.1,0) := by
  let c := fun z => fderiv ℝ G z (0,1)
  have hc : ContinuousAt c (o,0) := (h.continuousAt_fderiv (by decide)).clm_apply continuousAt_const
  have he (w : E) (t : ℝ) (hs : ContDiffAt ℝ 1 G (w,t)) :
      deriv (fun s=>G (w,s)) t=c (w,t) :=
    ((hs.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t w).prodMk (hasDerivAt_id' t))).deriv
  rw [he o 0 h] at hd
  obtain ⟨A,hA,hg⟩ := Motion.duration ((h.eventually (by simp)).and (hc.eventually_mem (Iio_mem_nhds hd)))
  filter_upwards [continuousAt_fst.eventually hg,continuousAt_snd.eventually_mem (Iio_mem_nhds hA)]
    with z hr hz ht
  have hs (t : ℝ) (ht : t∈Icc 0 A) : deriv (fun s=>G (z.1,s)) t<0 := by
    rw [he _ _ (hr t ht).1];exact (hr t ht).2
  have ha : StrictAntiOn (fun t=>G (z.1,t)) (Icc 0 A) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t hh=>(differentiableAt_of_deriv_ne_zero (hs t hh).ne).continuousAt.continuousWithinAt)
      (fun t hh=>hs t (interior_subset hh))
  exact ha ⟨le_rfl,hA.le⟩ ⟨ht.le,hz.le⟩ ht

end Glow

end Chambers.Ascend.Duets.OneEach
