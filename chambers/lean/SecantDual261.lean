import SecantFlux261
import Dual261

/-! Simultaneous Hopf bifurcations at the two points of the
horizontal secant. The weighted divergence is a negative
multiple of the square of the transverse coordinate. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Dual
open Double (secant)
open Dulac (cut tau V phi SplitCut)
open Angle (along)
open Chambers.Affine (sizes)
variable {a b c : ℝ}

def F (a b c : ℝ) := secant a b c 0
def second : Plane := (1,0)
def slope (a : ℝ) : Plane := (-a,0)
def beta (a c : ℝ) := (2*c-a)/a

theorem split_phi (ha : 1 < a) (b c : ℝ) (z : Space) :
    phi (F a b c) (beta a c) (slope a) z = b*(a-2*c)*z.1.2^2 := by
  have hn := (zero_lt_one.trans ha).ne'
  simp [phi,tau,cut,hom,slope,beta,along,F,secant]
  field_simp
  ring

theorem no_cut_zero (ha : 1 < a) (h : b*(a-2*c) < 0) (z : Space)
    (hm : z ∈ disk) (hz : compact (F a b c) z = 0) : cut (slope a) z ≠ 0 := by
  intro he
  have hv := Dulac.cross_rate (F a b c) z (slope a)
  rw [he,hz,show cut (slope a) 0 = 0 by simp [cut,along]] at hv
  have hf : phi (F a b c) (beta a c) (slope a) z = 0 := by
    rw [phi,he,show along (slope a) (hom (F a b c) z.1 z.2) = 0 by linarith]
    ring
  rw [split_phi ha] at hf
  have hy : z.1.2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hf).resolve_left h.ne)
  have hw : z.2 = a*z.1.1 := by simp [cut,along,slope] at he; linarith
  have hk := congrArg (fun u : Space => u.1.2) hz
  simp [compact,hom,F,secant,hy,hw] at hk
  have he' : (1-a)*z.1.1^2 = 0 := by linear_combination hk
  have hx : z.1.1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp he').resolve_left (sub_ne_zero.mpr ha.ne))
  have ht := hm.1
  simp [hy,hw,hx] at ht

def cert (ha : 1 < a) (h : b*(a-2*c) < 0) : SplitCut (F a b c) where
  beta := beta a c
  v := slope a
  ne := div_ne_zero (sub_ne_zero.mpr (sub_ne_zero.mp (right_ne_zero_of_mul h.ne)).symm)
    (zero_lt_one.trans ha).ne'
  sign z := by rw [split_phi ha]; exact mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg _)
  strict z hz := by rw [split_phi ha]; exact mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero hz)
  horizontal z hz := by simp [F,secant,compact,radial,hom,hz]
  free z hz := no_cut_zero ha h _ hz.1 hz.2.1

theorem traces (h : b*(a-2*c) < 0) (u : Plane) (hv : vel (F a b c) u = 0)
    (ht : tr (F a b c) u = 0) : u = 0 ∨ u = second := by
  have hn : 2*c-a ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (right_ne_zero_of_mul h.ne)).symm
  rw [F,Double.trace,zero_mul,zero_add] at ht
  have hy := (mul_eq_zero.mp ht).resolve_left hn
  rw [F,Double.motion] at hv
  have hx := congrArg Prod.snd hv
  simp [hy] at hx
  have hm : u.1*(u.1-1) = 0 := by linear_combination hx
  rcases mul_eq_zero.mp hm with hm|hm
  · exact .inl (Prod.ext hm hy)
  exact .inr (Prod.ext (sub_eq_zero.mp hm) hy)

theorem separates (ha : 1 < a) (h : b*(a-2*c) < 0) : (cert ha h).separates := by
  intro p q hp hq ht hu he
  rcases traces h _ hp ht with rfl|rfl <;> rcases traces h _ hq hu with rfl|rfl
  all_goals first | rfl | simp [V,cert,slope,along,second] at he; linarith

theorem clean (ha : 1 < a) (h : b*(a-2*c) < 0) (hi : ¬badInfinity (F a b c))
    (hs : SimpleZeros (F a b c)) (hn : ¬circuit (F a b c)) : Hopf.Dual (F a b c) 0 second :=
  ⟨by simp [second,Prod.ext_iff],hs,hi,hn,fun _ _ he => (cert ha h).no_orbit he,
    fun u hv _ ht => traces h u hv ht⟩

open FourCycles.Focus.General (R K mode D4_formula)
open FourCycles.Confinement (freq)

theorem first_other (ha : 1 < a) (b c : ℝ) :
    Hopf.first (F a b c) second = -(b*(a-2*c)) / (Real.sqrt (a-1))^3 := by
  let U := field (F a b c)
  let w := Real.sqrt (a-1)
  have hn : w ≠ 0 := (Real.sqrt_pos.2 (sub_pos.mpr ha)).ne'
  have hf : freq U second = w := by rw [freq,field_det,F,second,(Double.other _ _ _ _).2.2]
  have hr : R U second = 0 := by simp [R,U,field,F,secant,second,FourCycles.Poly.dx]
  have hk : K U second = w := by
    rw [K,hf]
    norm_num [U,field,F,secant,second,FourCycles.Poly.dx]
  have hm : mode U second = ⟨0,-a/w,b/w^2,w,0,c/w⟩ := by
    unfold mode
    simp only [FourCycles.Focus.General.poly,FourCycles.Focus.General.wave,FourCycles.Focus.General.back,
      FourCycles.Focus.General.frame,hr,hk]
    simp [FourCycles.Focus.General.original,U,field,F,secant]
    repeat' constructor
    all_goals field_simp
    all_goals ring
  change 8*FourCycles.Focus.General.D4 (mode U second) = -(b*(a-2*c)) / w^3
  rw [hm,D4_formula]
  dsimp only
  field_simp
  ring

def move (a b c t : ℝ) : Coeff := ![0,0,1,0,-a,b,0,-1,t,1,-2*t,c]

theorem limit (a b c : ℝ) : Tendsto (move a b c) (𝓝[>] 0) (𝓝 (F a b c)) := by
  have hc : Continuous (move a b c) := by
    apply continuous_pi; intro i; fin_cases i <;> simp [move] <;> fun_prop
  simpa [move,F,secant] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

theorem traces_move (a b c t : ℝ) :
    vel (move a b c t) 0 = 0 ∧ vel (move a b c t) second = 0 ∧
      tr (move a b c t) 0 = t ∧ tr (move a b c t) second = -t := by
  simp [move,vel,hom,second,tr]
  ring

theorem births (ha : 1 < a) (h : b*(a-2*c) < 0) (hc : Hopf.Dual (F a b c) 0 second) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), let g := move a b c t
      g ∈ U ∧ 0 < tr g 0 ∧ tr g second < 0 ∧ Affine.CW g 0 ∧
        sizes g 0 = (2,1) ∧ sizes g second = (2,1) := by
  have hd : Hopf.first (F a b c) 0 < 0 := by simpa [F,Hopf.secant_first] using h
  have he : 0 < Hopf.first (F a b c) second := by
    rw [first_other ha]
    exact div_pos (neg_pos.mpr h) (pow_pos (Real.sqrt_pos.mpr (sub_pos.mpr ha)) _)
  obtain ⟨hp,ht,hu⟩ := Double.origin a b c 0
  obtain ⟨hq,hv,hw⟩ := Double.other a b c 0
  have hm := hc.near (Hopf.cubic hp ht (hu.symm ▸ zero_lt_one) hd.ne)
    (Hopf.cubic hq hv (hw.symm ▸ sub_pos.mpr ha) he.ne')
  filter_upwards [(limit a b c).eventually hm,self_mem_nhdsWithin] with t hg hpos
  obtain ⟨hz,hz',ht,ht'⟩ := traces_move a b c t
  have h₁ := ht.symm ▸ (show 0 < t from hpos)
  have h₂ := ht'.symm ▸ (show -t < 0 from neg_neg_of_pos hpos)
  obtain ⟨hu,hp,hq⟩ := hg hz hz' (mul_neg_of_pos_of_neg h₁ hd) (mul_neg_of_neg_of_pos h₂ he)
  have ho := Affine.occupied_iff.mpr (show (sizes (move a b c t) 0).2 ≠ 0 by rw [hp]; norm_num)
  exact ⟨hu,h₁,h₂,Affine.CW.of_focus (Affine.occupied_focus ho).2 (by simp [Affine.jac,move]),hp,hq⟩

end Chambers.Dual
