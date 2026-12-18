import Direct261
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Connected.PathConnected

/-! A directed field with a positive first component can be put into
depressed-cubic coordinates at infinity. Moving within the appropriate
cusp complement gives explicit paths in U. -/
open Set
noncomputable section
namespace Chambers
namespace DirectedPath

def adjust (f : Coeff) (c u v : ℝ) : Coeff :=
  ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8,
    - f 5*(c^3+u*c+v), f 3 - f 5*(3*c^2+u), f 4 - 3*f 5*c]

def cusp (u v : ℝ) : ℝ := -4*u^3-27*v^2

theorem continuous_adjust {f : ℝ → Coeff} {c u v : ℝ → ℝ}
    (hf : Continuous f) (hc : Continuous c) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => adjust (f t) (c t) (u t) (v t)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [adjust] <;> fun_prop

theorem adjust_direct {f : Coeff} (h : Direct 1 0 f) (c u v : ℝ) :
    Direct 1 0 (adjust f c u v) := by
  intro z hz
  simpa [projection,adjust,hom] using h z hz

theorem leading_pos {f : Coeff} (h : Direct 1 0 f) : 0 < f 5 := by
  simpa [projection,hom] using h ((0,1),0) (by simp)

theorem adjust_delta (f : Coeff) (c u v : ℝ) :
    delta (adjust f c u v) = (f 5)^4*cusp u v := by
  simp [adjust,delta,Binary.delta,cusp]
  ring

theorem adjust_mem {f : Coeff} (h : Direct 1 0 f) {c u v : ℝ}
    (hd : cusp u v ≠ 0) : adjust f c u v ∈ U := by
  apply (adjust_direct h c u v).regular
  rw [adjust_delta]
  exact mul_ne_zero (pow_ne_zero _ (leading_pos h).ne') hd

theorem adjust_onto {f : Coeff} (h : Direct 1 0 f) :
    ∃ c u v, adjust f c u v = f := by
  have hp := (leading_pos h).ne'
  let c := (f 4 - f 11) / (3*f 5)
  let u := (f 3 - f 10) / f 5 - 3*c^2
  let v := -f 9 / f 5 - c^3 - u*c
  have h₁ : f 4 - 3*f 5*c = f 11 := by unfold c; field_simp; ring
  have h₂ : f 3 - f 5*(3*c^2+u) = f 10 := by unfold u; field_simp; ring
  have h₃ : -f 5*(c^3+u*c+v) = f 9 := by unfold v; field_simp; ring
  refine ⟨c,u,v,?_⟩
  funext i
  fin_cases i <;> simp [adjust,h₁,h₂,h₃]

def fixed : Coeff := ![1,0,0,1,0,1,0,0,0,0,0,0]

theorem fixed_direct : Direct 1 0 fixed := by
  rintro ⟨⟨x,y⟩,w⟩ hn
  have hs : x ≠ 0 ∨ y ≠ 0 ∨ w ≠ 0 := by
    by_contra! h
    exact hn (by simp [h.1,h.2.1,h.2.2])
  simp [projection,hom,fixed]
  rcases hs with hx|hy|hw <;> positivity

def blend (s t r : ℝ) : ℝ := (1-r)*s+r*t

theorem blend_pos {s t r : ℝ} (hs : 0 < s) (ht : 0 < t) (hr : r ∈ Icc 0 1) :
    0 < blend s t r := by
  rcases eq_or_lt_of_le hr.1 with h|h
  · simp [blend,← h,hs]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2) hs.le) (mul_pos h ht)

theorem mix {f g : Coeff} (h : Direct 1 0 f) (h' : Direct 1 0 g)
    {r : ℝ} (hr : r ∈ Icc 0 1) : Direct 1 0 ((1-r) • f+r • g) := by
  intro z hz
  have hp := blend_pos (h z hz) (h' z hz) hr
  convert hp using 1
  simp [hom,projection,blend]
  ring

theorem eliminate {f : Coeff} (h : Direct 1 0 f) (c u v : ℝ)
    (hc : cusp u v ≠ 0) : JoinedIn U (adjust f c u v) (adjust fixed 0 u v) := by
  let F (s : ℝ) := adjust ((1-s) • f + s • fixed) ((1-s)*c) u v
  have hf : Continuous F := continuous_adjust (by fun_prop) (by fun_prop)
    continuous_const continuous_const
  refine JoinedIn.ofLine hf.continuousOn (by simp [F]) (by simp [F]) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact adjust_mem (mix h fixed_direct ht) hc

def center (u v : ℝ) : Coeff := adjust fixed 0 u v

theorem join {a b c d : ℝ}
    (h : ∀ t ∈ Icc (0:ℝ) 1, cusp (blend a c t) (blend b d t) ≠ 0) :
    JoinedIn U (center a b) (center c d) := by
  have hf : Continuous (fun t => center (blend a c t) (blend b d t)) :=
    continuous_adjust continuous_const continuous_const (by unfold blend; fun_prop)
      (by unfold blend; fun_prop)
  refine JoinedIn.ofLine hf.continuousOn (by simp [blend]) (by simp [blend]) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact adjust_mem fixed_direct (h t ht)

@[simp] theorem blend_self (v t : ℝ) : blend v v t = v := by unfold blend; ring

theorem rising {u v : ℝ} (h : 0 < cusp u v) :
    JoinedIn U (center u v) (center (-1) 0) := by
  have hn : u < 0 := by
    by_contra! hh
    have hp := pow_nonneg hh 3
    unfold cusp at h
    linarith [sq_nonneg v]
  have a : JoinedIn U (center u v) (center u 0) := by
    apply join
    intro t ht
    rw [blend_self]
    have hh : (blend v 0 t)^2 ≤ v^2 := by
      have h' : (1-t)^2 ≤ 1 := by nlinarith [ht.1,ht.2]
      simpa [blend,mul_pow] using mul_le_mul_of_nonneg_right h' (sq_nonneg v)
    unfold cusp at h ⊢
    linarith
  refine a.trans (join ?_)
  intro t ht
  rw [blend_self]
  have hh := blend_pos (neg_pos.mpr hn) (show (0:ℝ)<1 by norm_num) ht
  have hn' : blend u (-1) t ≠ 0 := by unfold blend at hh ⊢; linarith
  simp [cusp,hn']

theorem falling {u v : ℝ} (h : cusp u v < 0) :
    JoinedIn U (center u v) (center 1 0) := by
  let m := 1+|u|
  have hm : 0 < m := by dsimp [m]; positivity
  have a : JoinedIn U (center u v) (center m v) := by
    apply join
    intro t ht
    rw [blend_self]
    have hu : u ≤ blend u m t := by
      have h' := mul_nonneg ht.1 (sub_nonneg.mpr (show u ≤ m by dsimp [m]; linarith [le_abs_self u]))
      unfold blend
      linarith
    have hh : u^3 ≤ (blend u m t)^3 := by
      let z := blend u m t
      have h₂ : 0 ≤ z^2 + z*u + u^2 := by nlinarith [sq_nonneg (u+z)]
      dsimp only [z] at h₂
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu) h₂]
    unfold cusp at h ⊢
    linarith
  refine a.trans (join ?_)
  intro t ht
  have h' := pow_pos (blend_pos hm (show (0:ℝ)<1 by norm_num) ht) 3
  unfold cusp
  linarith [sq_nonneg (blend v 0 t)]

def normal (n : ℕ) : Coeff := if n=3 then center (-1) 0 else center 1 0

theorem normalize {f : Coeff} (h : Direct 1 0 f) (hf : f ∈ U) :
    JoinedIn U f (normal (angularTag f)) := by
  obtain ⟨c,u,v,he⟩ := adjust_onto h
  have hd := adjust_delta f c u v
  rw [he] at hd
  have hc : cusp u v ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hd
    exact delta_ne_zero hf hd
  have hpos := pow_pos (leading_pos h) 4
  have ha := eliminate h c u v hc
  rw [he] at ha
  refine ha.trans ?_
  change JoinedIn U (center u v) (normal (if 0 < delta f then 3 else 1))
  rcases lt_or_gt_of_ne hc with hn | hp
  · have hl : delta f < 0 := by rw [hd]; exact mul_neg_of_pos_of_neg hpos hn
    simpa [normal,hl.not_gt] using falling hn
  · have hl : 0 < delta f := by rw [hd]; exact mul_pos hpos hp
    simpa [normal,hl] using rising hp

end DirectedPath
end Chambers
