import DuplexAlgebra261
import BinestExact261
import TraceLift261

/-! The nine algebraic bands give paths at simultaneous zero
trace. The trace-wall transport detunes each compact path. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Dual.Tied
open ChamberDoublePlane Chambers.Affine
variable {a b c : ℝ} {x y : Point} {i : Label} {f g : Coeff}

def point (x : Point) : TraceWall.S := (F x.1 x.2.1 x.2.2,0,second)
abbrev wall := TraceWall.locus 1 (-1)
theorem cont : Continuous point := by
  have h : Continuous (fun x : Point => F x.1 x.2.1 x.2.2) := by
    apply continuous_pi
    intro j;fin_cases j <;> simp [F,Double.secant] <;> fun_prop
  exact h.prodMk continuous_const
theorem good (h : x∈ChamberDoublePlane.canonical) : point x∈wall := by
  obtain ⟨a,b,c⟩ := x
  obtain ⟨ha,hs,_,_⟩ := conditions.mp h
  have hc := entirety h
  have hz : Hopf.first (F a b c) 0 ≠0 := by simpa [F,Hopf.secant_first] using hs.ne
  have hh : Hopf.first (F a b c) second ≠0 := by
    rw [first_other ha];exact div_ne_zero (neg_ne_zero.mpr hs.ne) (pow_ne_zero _ (Real.sqrt_pos.mpr (sub_pos.mpr ha)).ne')
  have hfair : TraceWall.Fair (F a b c) := by
    apply TraceWall.fair hc.simple hc.infinite (by rintro ⟨z,T,hz,_⟩;exact hc.no_orbit _ _ hz) hc.nocircuit
    intro p hp
    rcases hc.only p hp.1 hp.2.1 hp.2.2 with rfl|rfl <;> assumption
  obtain ⟨hu,ht,hd⟩ := Double.origin a b c 0
  obtain ⟨hr,he,hj⟩ := Double.other a b c 0
  change TraceWall.Wall (Double.secant a b c 0) 0 (1,0) 1 (-1)
  exact ⟨hc.simple,hc.infinite,hfair,⟨hu,by rw [ht,mul_zero],hd.symm ▸ zero_lt_one,one_ne_zero⟩,
    ⟨hr,by rw [he,mul_zero],hj.symm ▸ sub_pos.mpr ha,by norm_num⟩,hc.distinct,
    fun p hp => hc.only p hp.1 hp.2.1 hp.2.2⟩

theorem band_join (hx : x∈band i) (hy : y∈band i) : JoinedIn wall (point x) (point y) := by
  have ht := (pathConnected_band i).image cont
  apply (ht.joinedIn _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)).mono
  rintro _ ⟨u,hu,rfl⟩
  exact good (band_subset _ hu)

def Access (f : Coeff) (x : Point) :=
  ∃ u : TraceWall.S, JoinedIn U f u.1 ∧ JoinedIn wall u (point x)
theorem Access.prepend (h : Access g x) (hf : JoinedIn U f g) : Access f x := by
  obtain ⟨u,hu,hv⟩ := h
  exact ⟨u,hf.trans hu,hv⟩
theorem Access.change (h : Access f x) (hx : x∈band i) (hy : y∈band i) : Access f y := by
  obtain ⟨u,hu,hv⟩ := h
  exact ⟨u,hu,hv.trans (band_join hx hy)⟩
theorem Access.join (h : Access f x) (h' : Access g x) : JoinedIn U f g := by
  obtain ⟨u,hu,hk⟩ := h
  obtain ⟨v,hv,hl⟩ := h'
  exact (hu.trans (TraceWall.joins (hk.trans hl.symm) hu.target_mem hv.target_mem)).trans hv.symm

def touches (f : Coeff) := ∃ x∈ChamberDoublePlane.canonical, Access f x
def subset (s : ℝ) : Set (CenteredComponents s unequalCounts) :=
  {z | ∃ u : Fields s,touches u ∧ ConnectedComponents.mk u=z}
end Chambers.Dual.Tied
