import AscendPressBend261

/-! A gain in the constant term at an ordinary mark
produces a strict comparison graph for earlier points
on a path tangent to the angular variation. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Press
open FourCycles (Params)
open Ascend (Base LargerSide)
open Pull (edit edited shift expand outruns remainder)
variable {p : Params} (u : Flight p)

include u in
theorem fence (hp : LargerSide p) (h₀ : p.R p.A=0) {b : ℝ} (hb : 0<b) :
    ∃ d M, 0<d ∧ 0<M ∧ ∀ c, 0<c → ∀ t : Params, LargerSide t → t.q=p.q → t.C=p.C →
      t.A=p.A+c*(V p).1 → p.e+c*((V p).2.1-d)≤t.e →
      p.j+c*((V p).2.2+b)+c^2*M<t.j → Nonempty (Fence t) := by
  obtain ⟨a,d,hd,ha⟩ := allowance u hb
  let f := leaning u a
  let g := rocking u a
  obtain ⟨B,hB⟩ := change_bound u a
  obtain ⟨M,hM,hr⟩ := remainder p (drift p b d) B
  refine ⟨d,M,hd,hM,?_⟩
  intro c hc t ht hq hC hA he hj
  obtain ⟨h₁,h₂⟩ := edit (g:=f) c u.tangent_bound u.end_high (fun y hy => (hB y hy).1)
  obtain ⟨h₃,h₄⟩ := edit (g:=g) c u.ratio_bound u.ratioTerm_high (fun y hy => (hB y hy).2)
  refine ⟨⟨ht,p,hq,hC,u,edited u.tangent f c,edited u.ratioTerm g c,?_,h₁,h₃,h₂,h₄,?_⟩⟩
  · intro y hy
    apply ((u.tangent_rate hy).fun_add ((change_D u hp h₀ hy a).const_mul c)).congr_deriv
    unfold edited g;ring
  intro y hy
  apply sub_pos.mp
  let m := u.tangent y
  let n := u.ratioTerm y
  apply lt_of_le_of_lt _ (outruns (r:=Pull.shift p (drift p b d) c) hq hC hA he hj hy)
  change 0≤res (Pull.shift p (drift p b d) c) (m+c*f y) y-
    (n+c*g y)*Flight.run (Pull.shift p (drift p b d) c) (m+c*f y) y+c^2*M
  rw [expand]
  have hQ := (u.run_pos hy).ne'
  have hz : n*Flight.run p m y=res p m y := div_mul_cancel₀ _ hQ
  unfold f g
  rw [hz,change_rate u a b d hy]
  have hh := hr (leaning u a y) (rocking u a y) y hy (hB y hy).1 (hB y hy).2
  have hn : 0≤b-d*y+(1+y)*a*bendK p 0 (u.sheet y) := by
    have hk := ha _ (u.sheet_mem hy)
    change d≤b*(1-Flight.wing y)+a*bendK p 0 (u.sheet y) at hk
    rw [Flight.wing_id hy] at hk
    have hg := mul_le_mul_of_nonneg_left hk (show 0≤1+y by positivity)
    field_simp at hg
    linarith only [hg,hd]
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg c),mul_nonneg hc.le hn]

end Chambers.Bautin.Sky.Press