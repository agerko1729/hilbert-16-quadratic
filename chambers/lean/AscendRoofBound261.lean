import AscendRoofTriple261

/-! A strict finite subsolution follows from the same
square identity using the upper bound by the untilted
response when the saddle index exceeds one half. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Pull
open FourCycles (Params)
open FourCycles.Variation (κ)
open Ascend (Base LargerSide)
variable {p : Params} (u : Flight p.flipped)

def cost (p : Params) := max (-κ p) 0 * p.q^2
def W₀ (p : Params) : Base := ((V p).1,(V p).2.1+cost p,(V p).2.2)

theorem bonus (hp : 1/2≤p.q) {y : ℝ} (hy : 0<y) :
    0≤square p y+cost p*y := by
  have h₁ : 0≤1/(1+y) := by positivity
  have h₂ : 1/(1+y)≤2*p.q := by
    have ht : 1/(1+y)≤1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hg : (p.q-1/(1+y))^2≤p.q^2 := by
    linarith only [mul_nonneg h₁ (sub_nonneg.mpr h₂)]
  have hs := (mul_le_mul_of_nonneg_right (le_max_left (-κ p) 0) (sq_nonneg (p.q-1/(1+y)))).trans
    (mul_le_mul_of_nonneg_left hg (le_max_right _ _))
  unfold square cost
  linarith only [mul_le_mul_of_nonneg_right hs hy.le]

theorem upper_rem (r : Params) (v : Base) (B : ℝ) :
    ∃ M, 0<M ∧ ∀ b d y, 0<y → |(1+y)*b|≤B → |(1+y)*d|≤B → recoil r v b d y≤M := by
  have hc : Continuous (rem r v) := by unfold rem;fun_prop
  let S := Icc (0:ℝ) 1 ×ˢ (Icc (-B) B ×ˢ Icc (-B) B)
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M,hM⟩ := (hs.image hc).bddAbove
  refine ⟨|M|+1,by positivity,fun b d y hy hb hd => ?_⟩
  let z := (Flight.wing y,(1+y)*b,(1+y)*d)
  have hz : z∈S := ⟨Ioo_subset_Icc_self (Flight.wing_range hy),abs_le.mp hb,abs_le.mp hd⟩
  have he : rem r v z=recoil r v b d y := by
    simp only [rem,z,Flight.wing,recoil,QV,div_eq_mul_inv]
    generalize h : (1+r.q)⁻¹=t
    field_simp;ring
  rw [←he]
  exact (hM (mem_image_of_mem _ hz)).trans (by linarith only [le_abs_self M])

theorem roof (hp : LargerSide p) (hk : 1/2≤p.q) (hs : u.firstValue≤slope u.b) :
    ∃ M, 0<M ∧ ∀ c, c<0 → ∀ t : Params, LargerSide t → t.q=p.q → t.C=p.C →
      t.A=p.flipped.A+c*(W₀ p).1 → t.e≤p.flipped.e+c*(W₀ p).2.1 →
      t.j+c^2*M<p.flipped.j+c*(W₀ p).2.2 → Nonempty (Roof t) := by
  let f := fun y => shape p (u.tangent y) y
  let g := fun y => tilt p (u.tangent y) (u.ratioTerm y) y
  obtain ⟨B,_,hB⟩ := bound u hs
  obtain ⟨M,hM,hr⟩ := upper_rem p.flipped (W₀ p) B
  refine ⟨M,hM,?_⟩
  intro c hc t ht hq hC hA he hj
  obtain ⟨h₁,h₂⟩ := edit (g:=f) c u.tangent_bound u.end_high (fun y hy => (hB y hy).1)
  obtain ⟨h₃,h₄⟩ := edit (g:=g) c u.ratio_bound u.ratioTerm_high (fun y hy => (hB y hy).2)
  refine ⟨⟨ht,p.flipped,hq,hC,u,edited u.tangent f c,edited u.ratioTerm g c,?_,h₁,h₃,h₂,h₄,?_⟩⟩
  · intro y hy
    apply ((u.tangent_rate hy).fun_add ((move_D u hp hy).const_mul c)).congr_deriv
    unfold edited g;ring
  intro y hy
  apply sub_neg.mp
  let m := u.tangent y
  let n := u.ratioTerm y
  have hx := outruns (t:=shift p.flipped (W₀ p) c) (r:=t)
    (m:=m+c*f y) (n:=n+c*g y) hq.symm hC.symm hA.symm he hj hy
  suffices he : res (shift p.flipped (W₀ p) c) (m+c*f y) y-
      (n+c*g y)*Flight.run (shift p.flipped (W₀ p) c) (m+c*f y) y≤c^2*M by
    unfold edited
    exact lt_of_add_lt_add_right (by simpa only [zero_add] using (hx.trans_le he))
  rw [expand]
  have hQ := (u.run_pos hy).ne'
  have hz : n*Flight.run p.flipped m y=res p.flipped m y := div_mul_cancel₀ _ hQ
  have hg : g y*Flight.run p.flipped m y=RV p.flipped (V p) m y-square p y+
      f y*(Rm p.flipped m y-n*y^2)-n*QV p.flipped (V p) y := div_mul_cancel₀ _ hQ
  have hv : RV p.flipped (W₀ p) m y=RV p.flipped (V p) m y+cost p*y := by
    simp only [W₀,RV];ring
  rw [hz,hg,hv,show QV p.flipped (W₀ p) y=QV p.flipped (V p) y from rfl]
  have hh := hr (f y) (g y) y hy (hB y hy).1 (hB y hy).2
  have hn := bonus hk hy
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg c),mul_nonpos_of_nonpos_of_nonneg hc.le hn]

end Chambers.Bautin.Sky.Pull