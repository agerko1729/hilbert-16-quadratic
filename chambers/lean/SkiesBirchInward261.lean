import SkiesBirchEmber261
/-! The inward deformation of AscendRimInward261 on the
negative first-coefficient range. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Press.Birch
open Skies.Median.Haven.Birch (Cool)
open FourCycles (Params)
open FourCycles.Variation (lam b₀ κ)
open Ascend (Base)
open Pull (Rm Ry RV QV Qy Q_D R_D)
variable {p : Params} (u : Flight p) {y : ℝ}


open Ascend.Basin (Area)
theorem stem (h : Cool p) : (V p).1<0 := by
  have ha := h.pos
  apply div_neg_of_neg_of_pos _ (by positivity)
  exact neg_neg_of_pos (h.broad)
theorem top_off (h : Cool p) : 0<off p := div_pos (by linarith only [h.tall]) h.bank
theorem first_pos (h : Cool p) (hc : p.C<0) : 0<u.firstValue := by
  have ha := h.pos
  have ht := h.bank
  have hq := u.good.positive
  have he : p.j+(1-p.A)*off p+p.q*(off p)^2-dip p=
      p.A*(p.β-p.C+p.q^2*p.t^2/(1+p.q))-p.α := by
    rw [p.interpolate_j ha ht.ne',p.interpolate_e ha ht.ne']
    unfold off dip g Params.t
    field_simp;ring
  unfold Flight.firstValue
  have hg := u.good.force
  rw [he]
  apply div_pos _ (by unfold dip;positivity)
  have hh : 0≤p.A*(p.q^2*p.t^2/(1+p.q)) := by positivity
  linarith only [h.pole,mul_pos ha h.away,mul_neg_of_pos_of_neg ha hc,hh]

theorem speed_bound (h : Cool p) (hc : p.C<0) (hy : 0<y) :
    off p*y<Flight.run p (u.tangent y) y := by
  have ht : 0<u.tangent y := by
    rcases le_total u.firstValue (slope u.b) with he|he
    · exact (first_pos u h hc).trans_le (u.tangent_over he hy)
    exact (u.north.shape h.k_pos hc).1.trans_le (u.above_end he hy)
  unfold Flight.run
  linarith only [u.initial_speed,mul_pos ht (sq_pos_of_pos hy)]

theorem payment (h : Cool p) (hc : p.C<0) (d : Base) (hy : 0<y) :
    -(bill p d*(1+y)) ≤ stroke p d*levy p (u.tangent y) y := by
  have ho := top_off h
  have hp := u.run_pos hy
  have hh : |stroke p d*levy p (u.tangent y) y|≤bill p d*(1+y) := by
    unfold levy bill
    rw [←mul_div_assoc,abs_div,abs_of_pos hp,←mul_assoc,←mul_assoc,abs_mul,abs_mul,
      abs_of_pos hy,abs_of_pos (add_pos zero_lt_one hy),div_mul_eq_mul_div,div_le_div_iff₀ hp ho]
    linarith only [mul_le_mul_of_nonneg_left (speed_bound u h hc hy).le
      (mul_nonneg (abs_nonneg (stroke p d*κ p)) (add_pos zero_lt_one hy).le)]
  exact (abs_le.mp hh).1

theorem edit_rate (h : Cool p) (d : Base) (hy : 0<y) :
    let m:=u.tangent y
    let n:=u.ratioTerm y
    let a:=stroke p d
    RV p d m y+(a*shape p m y)*(Rm p m y-n*y^2)-n*QV p d y-(a*rock p m n y)*Flight.run p m y =
      a*levy p m y+(d.2.1-a*(V p).2.1)*y+(d.2.2-a*(V p).2.2) := by
  have he : d.1=stroke p d*(V p).1 := (div_mul_cancel₀ _ (stem h).ne).symm
  dsimp only
  have hh := (u.run_pos hy).ne'
  unfold rock tilt
  rw [mul_assoc (stroke p d) _ (Flight.run ..),sub_mul,div_mul_cancel₀ _ hh,div_mul_cancel₀ _ hh]
  unfold RV QV;rw [he];ring

open Pull (edited edit expand shift)
variable {d : Base}
theorem min_speed (h : Cool p) (hc : p.C<0) :
    ∃ r>0,∀ y,0<y → r≤u.tangent y := by
  rcases le_total u.firstValue (slope u.b) with he|he
  · exact ⟨_,first_pos u h hc,fun _ hy=>u.tangent_over he hy⟩
  exact ⟨_,(u.north.shape h.k_pos hc).1,fun _ hy=>u.above_end he hy⟩

theorem rate_min (h : Cool p) (hc : p.C<0) (hd : Gains p d) :
    ∃ D>0,∀ y,0<y →
      let m:=u.tangent y
      let n:=u.ratioTerm y
      let a:=stroke p d
      D≤RV p d m y+(a*shape p m y)*(Rm p m y-n*y^2)-n*QV p d y-(a*rock p m n y)*Flight.run p m y := by
  refine ⟨_,sub_pos.mpr hd.2,fun y hy=>?_⟩
  dsimp only;rw [edit_rate u h d hy]
  linarith only [payment u h hc d hy,mul_pos (sub_pos.mpr hd.1) hy]

theorem previous {r : Params} (h : Cool r) (hq : 0<r.q) {v : ℝ} (hv : 0<v) (hy : 0<y) :
    0<Flight.run r v y := by
  have ho := top_off h
  have hg : 0<g r := div_pos h.pos h.bank
  have hh : 0<g r-dip r := sub_pos.mpr (div_lt_self hg (by linarith))
  unfold Flight.run;positivity

include u in
theorem inward (h : Cool p) (hc : p.C<0) (hd : Gains p d) :
    ∀ᶠ s in 𝓝[<] (0:ℝ), ∀ r : Params,Cool r → r.q=p.q → r.C=p.C →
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

end Chambers.Bautin.Sky.Press.Birch