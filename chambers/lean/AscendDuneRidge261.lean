import AscendDuneNoBreeze261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky.Press
open FourCycles (Params)
open Ascend (Base LargerSide)
open Ascend.Dune (Sun)
open Pull (edit edited shift expand upper_rem)
variable {p:Params} (u:Flight p)
open Pull (rem recoil QV)
theorem lower_rem (r : Params) (v : Base) (B : ℝ) :
    ∃ M, 0<M ∧ ∀ b d y, 0<y → |(1+y)*b|≤B → |(1+y)*d|≤B → -M≤recoil r v b d y := by
  have hc : Continuous (rem r v) := by unfold rem;fun_prop
  let S := Icc (0:ℝ) 1 ×ˢ (Icc (-B) B ×ˢ Icc (-B) B)
  have hs : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M,hM⟩ := (hs.image hc).bddBelow
  refine ⟨|M|+1,by positivity,fun b d y hy hb hd => ?_⟩
  let z := (Flight.wing y,(1+y)*b,(1+y)*d)
  have hz : z∈S := ⟨Ioo_subset_Icc_self (Flight.wing_range hy),abs_le.mp hb,abs_le.mp hd⟩
  have he : rem r v z=recoil r v b d y := by
    simp only [rem,z,Flight.wing,recoil,QV,div_eq_mul_inv]
    generalize h : (1+r.q)⁻¹=t
    field_simp;ring
  rw [←he]
  exact le_trans (by linarith only [neg_abs_le M]) (hM (mem_image_of_mem _ hz))


theorem ridge (hp:Sun p) (h₀:p.R p.A=0) :
    ∃M,0<M ∧ ∀c:ℝ,∀t:Params,Sun t → t.q=p.q →
      t.A=p.A+c*(V p).1 → (∀y:ℝ,0<y→c^2*M<(t.C-p.C)*y^2+(t.e-p.e-c*(V p).2.1)*y+t.j-p.j-c*(V p).2.2) →
      ∃v:Lee t,v.tangent=edited u.tangent (leaning u 0) c := by
  let f:=leaning u 0
  let g:=rocking u 0
  let r:=V p
  obtain ⟨B,hB⟩:=change_bound u 0
  obtain ⟨M,hM,hr⟩:=lower_rem p r B
  refine ⟨M,hM,?_⟩
  intro c t ht hq hA hj
  obtain ⟨h₁,h₂⟩ := edit (g:=f) c u.tangent_bound u.end_high (fun y hy => (hB y hy).1)
  obtain ⟨h₃,h₄⟩ := edit (g:=g) c u.ratio_bound u.ratioTerm_high (fun y hy => (hB y hy).2)
  have hk:t.k=p.k:=by unfold Params.k;rw [hq]
  have hs:=(u.north.shape (sub_pos.mpr u.good.upper) u.good.endneg).2.2.1
  refine ⟨⟨ht,slope u.b,hk.symm ▸ hs,edited u.tangent f c,edited u.ratioTerm g c,?_,h₁,h₃,h₂,h₄,?_⟩,rfl⟩
  · intro y hy
    apply ((u.tangent_rate hy).fun_add ((sun_rate u hp h₀ hy 0).const_mul c)).congr_deriv
    unfold edited g;ring
  intro y hy
  let m:=u.tangent y
  let n:=u.ratioTerm y
  let w:=Pull.shift p r c
  have he':w.e=p.e+c*(V p).2.1:=rfl
  have hj':w.j=p.j+c*(V p).2.2:=rfl
  have hq':t.q=w.q:=hq
  have hA':t.A=w.A:=hA
  have hC':w.C=p.C:=rfl
  have hx (m n : ℝ) : res w m y-n*Flight.run w m y+c^2*M<res t m y-n*Flight.run t m y := by
    unfold res Flight.run off dip Sky.g Params.k
    rw [hq',hA',he',hj',hC']
    linarith only [hj y hy]
  apply sub_pos.mp
  unfold edited
  apply lt_of_le_of_lt _ (hx _ _)
  change 0≤res w (m+c*f y) y-(n+c*g y)*Flight.run w (m+c*f y) y+c^2*M
  unfold w
  rw [expand]
  have hz : n*Flight.run p m y=res p m y := div_mul_cancel₀ _ (u.run_pos hy).ne'
  have hw:=change_rate u 0 0 0 hy
  simp only [zero_mul,mul_zero,sub_zero,add_zero,drift] at hw
  rw [hz]
  have he:r=drift p 0 0:=by simp [r,drift]
  rw [he]
  unfold f g
  rw [change_rate u 0 0 0 hy]
  have hh := hr (leaning u 0 y) (rocking u 0 y) y hy (hB y hy).1 (hB y hy).2
  rw [he] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg c)]
end Chambers.Bautin.Sky.Press
