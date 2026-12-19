import JettyDuo261
import RockRefHigh261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Rock
open FourCycles Confinement One.Stable Ascend
open Perturb (coefficients)
variable {p:DoubleParams} {F:FourCycles.Field} {m:Plane} {x y:ℝ}
def model (p:DoubleParams):=coefficients p.field
@[simp] theorem field_eq (p:DoubleParams):field (model p)=p.field:=rfl
theorem horizon (p:DoubleParams):p.field.T (1,0)=0:=by simp [Field.T,Field.quad,Poly.quad,Poly.eval,DoubleParams.field,DoubleParams.chart,Perko.Chart.field]
theorem nest_ray (hv:F.T (1,0)=0) (m : Plane) : (F.nest m).encard ≤ (hits F m).encard := by
  classical
  have hx (G : Orbit) : ∃ x, G∈F.nest m → x∈hits F m ∧ launch m x∈G := by
    by_cases h : G∈F.nest m
    · obtain ⟨⟨hp,_⟩,he,hs⟩ := h
      obtain ⟨y,_,hy,hr⟩ := launches hp hs
      exact ⟨y true,fun _ => ⟨⟨disk_return hp hs he hv hy (hr true) _ ⟨hy,le_rfl⟩,
         sub_eq_zero.mpr (periodic_fixed hp hs he hv hy (hr true))⟩,hr true⟩⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose r hr using hx
  apply Set.encard_le_encard_of_injOn (f:=r) (fun G hG => (hr G hG).1)
  intro G hG K hK he
  exact hG.1.1.eq_of_mem hK.1.1 (he ▸ (hr G hG).2) (hr K hK).2
theorem changes (hg:m∈F.good) (hv:F.T (1,0)=0) (ht:F.trace m≠0) (hc:(F.nest m).encard=2) (d:Bool):
    ∃ z∈hits F m,if d then 0≤deriv (Confinement.delta F m) z else deriv (Confinement.delta F m) z≤0:=by
  have he: (hits F m).encard=2:=(le_antisymm (hit_count hg hv ht) (nest_ray hv m)).trans hc
  obtain ⟨x,y,hn,hu⟩:=encard_eq_two.mp he
  wlog h:x<y generalizing x y
  · exact this y x hn.symm (hu.trans (pair_comm ..)) (lt_of_le_of_ne (le_of_not_gt h) hn.symm)
  have hx:x∈hits F m:=by rw [hu];simp
  have hy:y∈hits F m:=by rw [hu];simp
  obtain ⟨Γ,hΓ,hp⟩:=hy.1.orbit hg.1 (sub_eq_zero.mp hy.2)
  have hm:launch m y∈Γ∩markRay m:=hΓ.symm ▸ mem_singleton _
  have hs:=periodic_inside hp.periodic hg hv hm.1
  have hr (z:ℝ) (hz:z∈Icc x y):HasRay F m z:=disk_return hp.periodic hs hg.1 hv hy.1.pos hm.1 z
    ⟨hx.1.pos.trans_le hz.1,hz.2⟩
  obtain ⟨z,hz,h₁,h₂⟩:=find_cross d (f:=Confinement.delta F m) h
    (fun z hz=>((hr z hz).regular hg.1).1.sub analyticAt_id) (by cases d <;> simp [hx.2,hy.2])
  exact ⟨z,⟨hr z hz,h₁⟩,h₂⟩
end Chambers.Rock