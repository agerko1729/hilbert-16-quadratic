import HighSlide261
import HighCandidate261

/-! The lower half-plane is protected as W decreases. This
comparison works without passing through a multiple equilibrium. -/
open Set
noncomputable section
namespace Chambers.Chart.Pair.Data
open Chambers.Affine Wheel
variable (a : Data) {s t : ℝ}

theorem step (h : a.Good) (hf : Free a.F) (hs : 0 < s) (ht : s^2*a.gamma < 4*a.k*a.A*a.h) :
    Blocked (a.shift s).F a.R := by
  intro K S hh
  let f := a.push s
  let g := (a.shift s).F
  have hm := a.frame s
  have he := a.stays s h
  have hg := a.shifted s h hs.le
  have hw (q : Plane) (hq : q ∈ Star a.R K) : q.2 < 0 := by
    have hv := hh.side (i:= -1) (a.shift s).rectangular hg.k (by rw [id6];norm_num)
      (by simpa using a.ytR h) _ hq
    linarith only [hv]
  have hv (q : Plane) (hq : q ∈ Star a.R K) (hq' : vel f q = 0) : vel g q = 0 := by
    obtain ⟨p,rfl⟩ := surj_frame hm q
    have hc := hw _ hq
    have hc' : p.2 < 0 := by simpa [act,matrix] using hc
    rcases a.all h ((frame_zeros hm p).mp hq') with rfl|rfl
    · exact (hc'.not_ge (a.ytL h).le).elim
    rw [he];exact hh.web.zero
  have hz : vel f a.R = 0 := he ▸ (frame_zeros hm a.R).mpr (a.right h)
  have hd := hm.eigenvalues a.R
  rw [he] at hd
  have hj : (jac g a.R).1.2 < 0 := by rw [Tilt.hand (a.shift s).rectangular];exact a.ytR h
  have hb : 0 < tr g a.R := ((a.shift s).branch hg hh.web.zero).2
  have h₀ := a.branch h (a.right h)
  refine hh.web.source_local (hm.regular.mpr hf.1) (hf.2.push hm) hz hv
    (hd.1.symm ▸ h₀.2) (hd.2.symm ▸ h₀.1) hb ?_ (a.separated s h) ?_
  · intro q hq
    exact mul_nonneg_of_nonpos_of_nonpos hj.le (a.inward s h hs ht q 1 (by simpa using (hw _ hq).le)).1
  intro q _ hq
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hb hj) ((a.inward s h hs ht q 0 (by simp)).2 hq rfl)

theorem zero_shift : a.shift 0 = a := by simp [shift]
theorem shift_sum (s t : ℝ) : (a.shift s).shift t = a.shift (s+t) := by simp [shift,sub_sub]

theorem cont : Continuous (fun s => (a.shift s).F) := by
  apply continuous_pi
  intro i;fin_cases i <;> simp [shift,F,rect,P,Q,C,E,m,H] <;> fun_prop

theorem slide_free (h : a.Good) (hf : Free a.F) (hs : 0 ≤ s)
    (ht : ∀ t ∈ Ioc 0 s, Blocked (a.shift t).F a.L) : Free (a.shift s).F := by
  rcases hs.eq_or_lt with rfl|hs
  · rwa [a.zero_shift]
  let δ := Real.sqrt (4*a.k*a.A*a.h/a.gamma)
  have hx : 0 < 4*a.k*a.A*a.h/a.gamma :=
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (zero_lt_one.trans h.k)) h.A) h.h) (a.gap h)
  have hd : 0 < δ := Real.sqrt_pos.mpr hx
  obtain ⟨n,hn⟩ := exists_nat_gt (s/δ)
  have hn' := (div_pos hs hd).trans hn
  let r := s/(n:ℝ)
  have hr : 0 < r := div_pos hs hn'
  have he : (n:ℝ)*r = s := mul_div_cancel₀ _ hn'.ne'
  have hlt : r < δ := (div_lt_iff₀ hn').mpr (by linarith only [(div_lt_iff₀ hd).mp hn])
  have hy : r^2*a.gamma < 4*a.k*a.A*a.h := by
    apply (lt_div_iff₀ (a.gap h)).mp
    have hh : δ^2 = _ := Real.sq_sqrt hx.le
    nlinarith only [hr,hlt,hh]
  have hi (k : ℕ) : k ≤ n → Free (a.shift ((k:ℝ)*r)).F := by
    induction k with
    | zero => simpa [zero_shift] using hf
    | succ k ih =>
      intro hk
      let b := a.shift ((k:ℝ)*r)
      let u := (k.succ:ℝ)*r
      have hb : b.Good := a.shifted _ h (by positivity)
      have hu : b.shift r = a.shift u := by
        rw [show b.shift r = a.shift ((k:ℝ)*r+r) from a.shift_sum _ _]
        congr 1; unfold u;push_cast;ring
      have hul : u ∈ Ioc 0 s := by
        refine ⟨by unfold u;positivity,?_⟩
        rw [←he];exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hr.le
      have hq := b.step hb (ih (by omega)) hr hy
      rw [hu] at hq
      exact (a.shift u).free (a.shifted _ h hul.1.le) (ht _ hul) hq
  rw [←he];exact hi _ le_rfl

theorem slide (h : a.Good) (hf : Free a.F) (hs : 0 ≤ s)
    (ht : ∀ t ∈ Ioc 0 s, Blocked (a.shift t).F a.L) : JoinedIn U a.F (a.shift s).F := by
  have hm (t : ℝ) (ht' : t ∈ Icc 0 s) : (a.shift t).F ∈ U :=
    (a.slide_free h hf ht'.1 (fun v hv => ht _ ⟨hv.1,hv.2.trans ht'.2⟩)).1
  have ht' := Twin.interval a.cont hs hm
  rwa [a.zero_shift] at ht'

end Chambers.Chart.Pair.Data
