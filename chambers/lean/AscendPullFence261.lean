import AscendPullWeight261
import AscendPullExpand261

/-! A strict finite supersolution follows from the
negative-square identity by bounding its remainder
over the entire graph. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Pull
open FourCycles (Params)
open Ascend (Base LargerSide)
variable {p : Params} (u : Flight p.flipped) {y : ℝ}

theorem fades {f : ℝ → ℝ} {B : ℝ} (h : ∀ y, 0<y → |(1+y)*f y|≤B) :
    (∀ y, 0<y → |f y|≤B) ∧ Tendsto f atTop (𝓝 0) := by
  have he (y : ℝ) (hy : 0<y) : (1+y)*|f y|≤B := by
    simpa [abs_mul,abs_of_pos (add_pos zero_lt_one hy)] using h y hy
  constructor
  · intro y hy
    linarith only [he y hy,mul_nonneg hy.le (abs_nonneg (f y))]
  apply Metric.tendsto_nhds.mpr
  intro e he'
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_gt_atTop (B/e)] with y hy hv
  rw [Real.dist_eq,sub_zero]
  have ht := (div_lt_iff₀ he').mp hv
  by_contra! hn
  linarith only [ht,he y hy,he',mul_le_mul_of_nonneg_left hn (add_pos zero_lt_one hy).le]

def edited (f g : ℝ → ℝ) (c y : ℝ) := f y+c*g y
theorem edit {f g : ℝ → ℝ} {B a : ℝ} (c : ℝ)
    (hb : ∃ D, 0<D ∧ ∀ y, 0<y → |f y|≤D) (ht : Tendsto f atTop (𝓝 a))
    (h : ∀ y, 0<y → |(1+y)*g y|≤B) :
    (∃ D, 0<D ∧ ∀ y, 0<y → |edited f g c y|≤D) ∧ Tendsto (edited f g c) atTop (𝓝 a) := by
  obtain ⟨D,hD,hf⟩ := hb
  obtain ⟨hg,ht'⟩ := fades h
  refine ⟨⟨D+|c| * |B|,by positivity,fun y hy => ?_⟩,?_⟩
  · apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (hf y hy) (mul_le_mul_of_nonneg_left ((hg y hy).trans (le_abs_self B)) (abs_nonneg c))
  unfold edited
  simpa only [mul_zero,add_zero] using ht.add (ht'.const_mul c)

theorem fence (hp : LargerSide p) (hk : FourCycles.Variation.κ p≤0) (hs : u.firstValue≤slope u.b) :
    ∃ M, 0<M ∧ ∀ c, c<0 → ∀ t : Params, LargerSide t → t.q=p.q → t.C=p.C →
      t.A=p.flipped.A+c*(V p).1 → p.flipped.e+c*(V p).2.1≤t.e →
      p.flipped.j+c*(V p).2.2+c^2*M<t.j → Nonempty (Fence t) := by
  let f := fun y => shape p (u.tangent y) y
  let g := fun y => tilt p (u.tangent y) (u.ratioTerm y) y
  obtain ⟨B,_,hB⟩ := bound u hs
  obtain ⟨M,hM,hr⟩ := remainder p.flipped (V p) B
  refine ⟨M,hM,?_⟩
  intro c hc t ht hq hC hA he hj
  obtain ⟨h₁,h₂⟩ := edit (g:=f) c u.tangent_bound u.end_high (fun y hy => (hB y hy).1)
  obtain ⟨h₃,h₄⟩ := edit (g:=g) c u.ratio_bound u.ratioTerm_high (fun y hy => (hB y hy).2)
  refine ⟨⟨ht,p.flipped,hq,hC,u,edited u.tangent f c,edited u.ratioTerm g c,?_,h₁,h₃,h₂,h₄,?_⟩⟩
  · intro y hy
    apply ((u.tangent_rate hy).fun_add ((move_D u hp hy).const_mul c)).congr_deriv
    unfold edited g;ring
  intro y hy
  apply sub_pos.mp
  let m := u.tangent y
  let n := u.ratioTerm y
  apply lt_of_le_of_lt _ (outruns (r:=shift p.flipped (V p) c) hq hC hA he hj hy)
  change 0≤res (shift p.flipped (V p) c) (m+c*f y) y-
    (n+c*g y)*Flight.run (shift p.flipped (V p) c) (m+c*f y) y+c^2*M
  rw [expand]
  have hQ := (u.run_pos hy).ne'
  have hz : n*Flight.run p.flipped m y=res p.flipped m y := div_mul_cancel₀ _ hQ
  have hg : g y*Flight.run p.flipped m y=RV p.flipped (V p) m y-square p y+
      f y*(Rm p.flipped m y-n*y^2)-n*QV p.flipped (V p) y := div_mul_cancel₀ _ hQ
  rw [hz,hg]
  have hh := hr (f y) (g y) y hy (hB y hy).1 (hB y hy).2
  have hn : square p y≤0 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hk hy.le) (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg c),mul_nonneg_of_nonpos_of_nonpos hc.le hn]

end Chambers.Bautin.Sky.Pull