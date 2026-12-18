import DuplexGlobal261

/-! Upward closed families in the normalized constant term. -/
open Set
noncomputable section
namespace Chambers.Fence.Two
open FourCycles (Params)
variable {p : Params} {j y : ℝ}

def rise (p : Params) (j : ℝ) : Params := {p with j}
@[simp] theorem rise_zero (p : Params) : rise p p.j=p := rfl
@[simp] theorem turn (p : Params) (j : ℝ) : (rise p j).flipped=rise p.flipped (j/p.A^2) := rfl
theorem Bay.rises (h : Bay p) (j : ℝ) : Bay (rise p j) := ⟨h.q,h.k,h.A,h.gap⟩
theorem grow (p : Params) (j y : ℝ) : (rise p j).R y=p.R y+j-p.j := by
  simp [Params.R,Params.xNull,rise];ring
theorem delta_fixed (p : Params) (j : ℝ) : diff (rise p j)=diff p := by
  unfold diff;rw [grow,grow];unfold rise;ring
theorem fixed (p : Params) (j : ℝ) : limit (rise p j)=limit p := by
  unfold limit; rw [delta_fixed];rfl
theorem Hub.rises (h : Hub p) (hj : p.j≤j) : Hub (rise p j) :=
  ⟨h.toBay.rises _,fun y hy he => by rw [grow];linarith only [h.enter y hy he,hj]⟩
theorem Clear.rises (h : Clear p) (hj : p.j≤j) : Clear (rise p j) := by
  rcases h with h|h|h
  · exact .inl h
  · exact .inr (.inl (by rwa [delta_fixed]))
  right;right;rw [grow,fixed];change limit p≤p.R p.A+j-p.j;linarith only [hj,h]
theorem OpenBay.rises (h : OpenBay p) (hj : p.j≤j) : OpenBay (rise p j) :=
  ⟨h.toHub.rises hj,h.high.rises hj,h.low.rises (div_le_div_of_nonneg_right hj (sq_nonneg _))⟩
def reserve (p : Params) := (1-p.A)^2/(4*p.q)+p.A*p.t-p.C*(1+p.A)^2+|p.e| *(1+p.A)

theorem Bay.floor (h : Bay p) (hy : y∈Icc (-1) p.A) (hne : y≠0) :
    p.j-reserve p≤p.R y := by
  have hk : 0<4*p.q := mul_pos (by norm_num) h.q
  have he : -(p.q*p.xNull y^2+(1-p.A)*p.xNull y)≤(1-p.A)^2/(4*p.q) := by
    apply (le_div_iff₀ hk).mpr
    nlinarith only [sq_nonneg (2*p.q*p.xNull y+1-p.A)]
  have hu : y*p.xNull y= -(p.A*p.t) := by rw [p.xNull_eq];field_simp
  have hm : |y|≤1+p.A := abs_le.mpr ⟨by linarith only [hy.1,h.A],by linarith only [hy.2]⟩
  have ht : y^2≤(1+p.A)^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg y) hm _
  have hh : -(p.e*y)≤|p.e| *(1+p.A) := by
    exact (neg_le_abs (p.e*y)).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left hm (abs_nonneg p.e))
  unfold reserve Params.R
  linarith only [he,hu,hh,mul_le_mul_of_nonpos_left ht h.C.le]

def boundary (p : Params) := 1+reserve p+|limit p|
def roof (p : Params) := max (boundary p) (boundary p.flipped*p.A^2)
theorem Bay.enough (h : Bay p) (hj : boundary p≤j) : Hub (rise p j) ∧ Clear (rise p j) := by
  unfold boundary at hj
  refine ⟨⟨h.rises j,fun y hy hz => ?_⟩,.inr (.inr ?_)⟩
  · rw [grow]
    linarith only [h.floor hy hz,hj,abs_nonneg (limit p)]
  rw [fixed,grow];change limit p≤p.R p.A+j-p.j
  have ht := h.floor ⟨by linarith only [h.A],le_rfl⟩ h.A.ne'
  linarith only [ht,hj,le_abs_self (limit p)]

theorem Bay.ready (h : Bay p) (hj : roof p≤j) : OpenBay (rise p j) := by
  obtain ⟨hm,he⟩ := h.enough ((le_max_left _ _).trans hj)
  exact ⟨hm,he,(h.flip.enough ((le_div_iff₀ (sq_pos_of_pos h.A)).mpr ((le_max_right _ _).trans hj))).2⟩

theorem rising (p : Params) : Continuous (fun j => model (rise p j)) := by
  dsimp only [model,asRaw,Offset.Raw.make,rise];fun_prop
theorem OpenBay.up (h : OpenBay p) (hj : p.j≤j) : JoinedIn U (model p) (model (rise p j)) := by
  have he := ((convex_Icc (𝕜:=ℝ) p.j j).isPathConnected (nonempty_Icc.mpr hj)).image (rising p)
  apply (he.joinedIn _ (mem_image_of_mem _ (left_mem_Icc.mpr hj)) _
    (mem_image_of_mem _ (right_mem_Icc.mpr hj))).mono
  rintro _ ⟨z,hz,rfl⟩
  exact (h.rises hz.1).regular
end Chambers.Fence.Two
