import BautinConnect261
import EscapeGraph261
import WheelEnd261

/-! A forced west-to-north connection is a strictly rising
graph over every positive ordinate. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open FourCycles (Params)
variable {p : Params}

structure Flight (p : Params) where
  good : Upper p
  b : Space
  north : North p b
  z : ℝ → Space
  arc : Arc (model p) west b z
  inner : ∀ t, 0<(z t).2
  above : ∀ t, 0<(z t).1.2

namespace Flight
variable (u : Flight p)

def x (t : ℝ) := (affine (u.z t)).1
def y (t : ℝ) := (affine (u.z t)).2
def v (t : ℝ) := u.x t*u.y t+g p

theorem pos (t : ℝ) : 0<u.y t := div_pos (u.above t) (u.inner t)

theorem normal (t : ℝ) : (vel (model p) (affine (u.z t))).2=u.v t := by
  simp [vel,hom,model,v,x,y,g];ring

theorem xy : Tendsto (fun t => u.x t*u.y t) atBot (𝓝 (-g p/(1+p.q))) :=
  product u.arc.orbit u.arc.start u.inner u.good.positive u.good.upper

theorem bottom : Tendsto u.y atBot (𝓝 0) := by
  have hx := continuous_fst.fst.continuousAt.tendsto.comp u.arc.start
  have hw := continuous_snd.continuousAt.tendsto.comp u.arc.start
  have hm : west.1.1≠0 := by norm_num [west]
  have hh := u.xy.mul (hw.div hx hm)
  change Tendsto _ _ (𝓝 (_*(0/(-1:ℝ)))) at hh
  rw [zero_div,mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hx.eventually (eventually_ne_nhds hm)] with t ht
  have hk := (u.inner t).ne'
  change (u.z t).1.1≠0 at ht
  dsimp [x,y,affine]
  field_simp

theorem top : Tendsto u.y atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  have hv := (continuous_fst.snd.continuousAt.tendsto.comp u.arc.stop).sub
    ((continuous_snd.continuousAt.tendsto.comp u.arc.stop).const_mul B)
  rw [u.north.pole,mul_zero,sub_zero] at hv
  filter_upwards [hv.eventually (lt_mem_nhds u.north.upper)] with t ht
  exact (le_div_iff₀ (u.inner t)).mpr (sub_pos.mp ht).le

theorem ratio : Tendsto (fun t => u.x t/u.y t) atTop (𝓝 (slope u.b)) := by
  have h := (continuous_fst.fst.continuousAt.tendsto.comp u.arc.stop).div
    (continuous_fst.snd.continuousAt.tendsto.comp u.arc.stop) u.north.upper.ne'
  refine h.congr' (.of_forall fun t => ?_)
  have h₁ := (u.inner t).ne'
  have h₂ := (u.above t).ne'
  dsimp [x,y,affine];field_simp

theorem eventual : ∀ᶠ t in atTop, 0<u.v t := by
  have hp := u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg
  filter_upwards [u.ratio.eventually (lt_mem_nhds hp.1)] with t ht
  have hx : 0<u.x t := (div_pos_iff_of_pos_right (u.pos t)).mp ht
  exact add_pos (mul_pos hx (u.pos t)) u.good.force

theorem simple : Injective (affine ∘ u.z) := by
  apply Wheel.affine_inj u.arc.orbit.mem u.inner
  have hn {a b : ℝ} (h : a<b) (he : u.z b=u.z a) : False := by
    have hh := u.arc.orbit.period_of_hit he
    have hr (n : ℕ) : u.z ((n:ℝ)*(b-a))=u.z 0 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,hh,ih]
    obtain ⟨r,hr'⟩ := eventually_atTop.mp (u.top.eventually (eventually_gt_atTop (u.y 0)))
    obtain ⟨n,hn⟩ := exists_nat_gt (r/(b-a))
    have hv := hr' _ ((div_lt_iff₀ (sub_pos.mpr h)).mp hn).le
    unfold y at hv
    rw [hr] at hv
    exact lt_irrefl _ hv
  intro s t he
  rcases lt_trichotomy s t with h|h|h
  · exact (hn h he.symm).elim
  · exact h
  exact (hn h he).elim

theorem dx (t : ℝ) : HasDerivAt u.x ((u.z t).2*(vel (model p) (affine (u.z t))).1) t :=
  (u.arc.orbit.affine_rate (u.inner t).ne').fst

theorem dy (t : ℝ) : HasDerivAt u.y ((u.z t).2*u.v t) t := by
  rw [←u.normal]
  exact (u.arc.orbit.affine_rate (u.inner t).ne').snd

theorem positive (t : ℝ) : 0<u.v t := by
  have hd (s : ℝ) := ((u.dx s).fun_mul (u.dy s)).add_const (g p)
  refine Wheel.Escape.increasing (fun s => (u.dy s).differentiableAt)
    (fun s => (hd s).differentiableAt) u.pos u.bottom u.top u.eventual ?_ ?_ ?_ ?_ t
  · intro s hs;rw [(u.dy s).deriv];exact mul_pos (u.inner s) hs
  · intro s hs;rw [(u.dy s).deriv];exact mul_neg_of_pos_of_neg (u.inner s) hs
  · intro s hs
    have h₁ : (vel (model p) (affine (u.z s))).1≠0 := by
      intro hn
      have hh : vel (model p) (affine (u.z s))=0 := Prod.ext hn ((u.normal s).trans hs)
      apply u.arc.orbit.moving s
      unfold compact radial
      rw [hom_affine (u.inner s).ne',hh]
      simp
    change u.v s=0 at hs
    rw [(hd s).deriv,hs,mul_zero,mul_zero,add_zero]
    exact mul_ne_zero (mul_ne_zero (u.inner s).ne' h₁) (u.pos s).ne'
  intro s r he
  have hy : u.y s=u.y r := congrArg Prod.fst he
  have hv : u.x s*u.y s+g p=u.x r*u.y r+g p := congrArg Prod.snd he
  rw [hy] at hv
  exact u.simple (Prod.ext (mul_right_cancel₀ (u.pos r).ne' (add_right_cancel hv)) hy)

theorem mono : StrictMono u.y := strictMono_of_deriv_pos fun t => by
  rw [(u.dy t).deriv];exact mul_pos (u.inner t) (u.positive t)

end Flight
end Chambers.Bautin.Sky
