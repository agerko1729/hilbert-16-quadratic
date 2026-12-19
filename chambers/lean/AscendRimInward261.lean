import AscendRimGain261
import AscendRoofBound261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Press
open FourCycles (Params)
open FourCycles.Variation (lam b₀ κ)
open Ascend (Base)
open Pull (Rm Ry RV QV Qy Q_D R_D)
variable {p : Params} (u : Flight p) {y : ℝ}


open Ascend.Basin (Area)
open Pull (edited edit expand shift)
variable {d : Base}
theorem min_speed (h : Area p) (hc : p.C<0) :
    ∃ r>0,∀ y,0<y → r≤u.tangent y := by
  rcases le_total u.firstValue (slope u.b) with he|he
  · exact ⟨_,first_pos u h hc,fun _ hy=>u.tangent_over he hy⟩
  exact ⟨_,(u.north.shape h.k_pos hc).1,fun _ hy=>u.above_end he hy⟩

theorem rate_min (h : Area p) (hc : p.C<0) (hd : Gains p d) :
    ∃ D>0,∀ y,0<y →
      let m:=u.tangent y
      let n:=u.ratioTerm y
      let a:=stroke p d
      D≤RV p d m y+(a*shape p m y)*(Rm p m y-n*y^2)-n*QV p d y-(a*rock p m n y)*Flight.run p m y := by
  refine ⟨_,sub_pos.mpr hd.2,fun y hy=>?_⟩
  dsimp only;rw [edit_rate u h d hy]
  linarith only [payment u h hc d hy,mul_pos (sub_pos.mpr hd.1) hy]

theorem multiplies {g : ℝ → ℝ} {B : ℝ} (b : ℝ) (h : ∀ y,0<y→|(1+y)*g y|≤B) :
    ∀ y,0<y→|(1+y)*(b*g y)|≤|b| *B := by
  intro y hy
  rw [mul_left_comm,abs_mul]
  exact mul_le_mul_of_nonneg_left (h _ hy) (abs_nonneg _)

theorem previous {r : Params} (h : Area r) (hq : 0<r.q) {v : ℝ} (hv : 0<v) (hy : 0<y) :
    0<Flight.run r v y := by
  have ho := top_off h
  have hg : 0<g r := div_pos h.pos h.bank
  have hh : 0<g r-dip r := sub_pos.mpr (div_lt_self hg (by linarith))
  unfold Flight.run;positivity

include u in
theorem inward (h : Area p) (hc : p.C<0) (hd : Gains p d) :
    ∀ᶠ s in 𝓝[<] (0:ℝ), ∀ r : Params,Area r → r.q=p.q → r.C=p.C →
      r.A=p.A+s*d.1 → r.e≤p.e+s*d.2.1 → r.j≤p.j+s*d.2.2 → Nonempty (Rim r) := by
  let a := stroke p d
  let f := fun y => a*shape p (u.tangent y) y
  let k := fun y => a*rock p (u.tangent y) (u.ratioTerm y) y
  obtain ⟨B,hB⟩ := rim_bound u
  let E := |a| *B
  have hf : ∀ y,0<y→|(1+y)*f y|≤E := multiplies a (fun y hy=>(hB y hy).1)
  have hk : ∀ y,0<y→|(1+y)*k y|≤E := multiplies a (fun y hy=>(hB y hy).2)
  obtain ⟨M,_,hr⟩ := Pull.upper_rem p d E
  obtain ⟨D,hD,he⟩ := rate_min u h hc hd
  obtain ⟨R,hR,ht⟩ := min_speed u h hc
  have h₁ : ∀ᶠ s in 𝓝 (0:ℝ),0<D+s*M := by
    exact (show Continuous (fun s:ℝ=>D+s*M) by fun_prop).continuousAt.eventually_mem (Ioi_mem_nhds (by simpa))
  have h₂ : ∀ᶠ s in 𝓝 (0:ℝ),0<R+s*E := by
    exact (show Continuous (fun s:ℝ=>R+s*E) by fun_prop).continuousAt.eventually_mem (Ioi_mem_nhds (by simpa))
  filter_upwards [h₁.filter_mono nhdsWithin_le_nhds,h₂.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with s h₁ h₂ hs r ha hq hC hA hE hJ
  change s<0 at hs
  obtain ⟨h₃,h₄⟩ := edit s u.tangent_bound u.end_high hf
  obtain ⟨h₅,h₆⟩ := edit s u.ratio_bound u.ratioTerm_high hk
  have hpos := hq.symm ▸ u.good.positive
  refine ⟨⟨hpos,ha.right,div_pos ha.pos ha.bank,p,hq,hC,u,edited u.tangent f s,edited u.ratioTerm k s,?_,h₃,h₅,h₄,h₆,?_,?_⟩⟩
  · intro y hy
    apply ((u.tangent_rate hy).fun_add (((rim_D u h.range hy).const_mul a).const_mul s)).congr_deriv
    unfold edited k;ring
  · intro y hy
    apply previous ha hpos _ hy
    have hn := (le_abs_self _).trans ((Pull.fades hf).1 y hy)
    unfold edited
    linarith only [ht y hy,mul_le_mul_of_nonpos_left hn hs.le,h₂]
  intro y hy
  let m := u.tangent y
  let n := u.ratioTerm y
  let b := m+s*f y
  let v := n+s*k y
  have hh : res r b y-v*Flight.run r b y ≤ res (Pull.shift p d s) b y-v*Flight.run (Pull.shift p d s) b y := by
    unfold Pull.shift res Flight.run off dip g Params.k
    rw [hq,hC,hA]
    linarith only [hJ,mul_le_mul_of_nonneg_right hE hy.le]
  apply sub_neg.mp
  apply hh.trans_lt
  unfold b v
  rw [expand,show n*Flight.run p m y=res p m y from div_mul_cancel₀ _ (u.run_pos hy).ne']
  have hh := mul_le_mul_of_nonneg_left (hr (f y) (k y) y hy (hf y hy) (hk y hy)) (sq_nonneg s)
  have ht := mul_le_mul_of_nonpos_left (he y hy) hs.le
  change s*(RV p d m y+f y*(Rm p m y-n*y^2)-n*QV p d y-k y*Flight.run p m y)≤s*D at ht
  linarith only [hh,ht,mul_neg_of_neg_of_pos hs h₁]

end Chambers.Bautin.Sky.Press
