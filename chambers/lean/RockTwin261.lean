import RockShield261
import SctJumpChanges261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Rock
open FourCycles Confinement One.Stable Ascend
open Perturb (coefficients)
open Offset (Raw)
open Tests (Ceiling chart spec)
variable {p:Raw} {F:FourCycles.Field} {m:Plane} {x y:ℝ}
variable {f:Coeff} {l u r:ℝ}
abbrev D:=Confinement.delta
def Switch (F:FourCycles.Field) (m:Plane) (l u:ℝ):=
  l<u ∧ (∀ y∈Icc l u,HasRay F m y) ∧ D F m l*D F m u<0
def Curved (F:FourCycles.Field) (m:Plane):=∀ r∈hits F m,
    deriv (D F m) r=0 → iteratedDeriv 2 (D F m) r≠0
namespace Switch
variable (w:Switch F m l u) (he:F.eval m=0)
include w he
theorem cont:ContinuousOn (D F m) (Icc l u):=fun _ hy=>
  (((w.2.1 _ hy).regular he).1.sub analyticAt_id).continuousAt.continuousWithinAt
theorem root:∃ x∈Ioo l u,x∈hits F m:=by
  have hh:0∈D F m '' Ioo l u:=by
    rcases mul_neg_iff.mp w.2.2 with ⟨hl,hu⟩|⟨hl,hu⟩
    · exact intermediate_value_Ioo' w.1.le (w.cont he) ⟨hu,hl⟩
    exact intermediate_value_Ioo w.1.le (w.cont he) ⟨hl,hu⟩
  obtain ⟨x,hx,h₁⟩:=hh
  exact ⟨x,hx,w.2.1 x (Ioo_subset_Icc_self hx),h₁⟩
theorem simple (hc:Curved F m) (hr:r∈Ioo l u) (hg:r∈hits F m)
    (h:∀ y∈Ioo l u,y∈hits F m → y=r):deriv (D F m) r≠0:=by
  intro hd
  apply hc r hg hd
  have ht:∀ y∈Ioo l u,D F m y=0 → y=r:=fun y hy hs=>h y hy ⟨w.2.1 y (Ioo_subset_Icc_self hy),hs⟩
  rcases mul_neg_iff.mp w.2.2 with ⟨hl,hu⟩|⟨hl,hu⟩
  · exact Sct.Jump.downhill (w.cont he) hr hl hu hg.2 hd ht
  exact Sct.Jump.uphill (w.cont he) hr hl hu hg.2 hd ht
end Switch
theorem precise (h:Corners.Room f m) (hh:(field f).T (1,0)=0)
    (hi:∀ r∈hits (field f) m,deriv (D (field f) m) r≠0):¬neutral f:=by
  apply Capture.nonneutral_of_hyperbolic
  intro G hg
  have hs:=h.surround hg
  have hz:=(field_eval ..).trans h.zero
  obtain ⟨u,_,hu,he⟩:=launches hg hs
  have hr:=disk_return hg hs hz hh hu (he true) _ ⟨hu,le_rfl⟩
  have hv:=periodic_fixed hg hs hz hh hu (he true)
  have hn:=hi (u true) ⟨hr,sub_eq_zero.mpr hv⟩
  rw [D,delta_eq hr hz,sub_ne_zero] at hn
  obtain ⟨Γ,hΓ,hP⟩:=hr.orbit hz hv
  have hj:launch m (u true)∈Γ∩markRay m:=hΓ.symm ▸ mem_singleton _
  rw [hg.eq_of_mem hP.periodic (he true) hj.1]
  exact ⟨_,_,hP,hn⟩
theorem exact_two (hh:(field f).T (1,0)=0) (hm:m∈(field f).good) (ht:tr f m≠0)
    (h:Ceiling (field f) m) (hx:x∈hits (field f) m) (hy:y∈hits (field f) m) (hn:x≠y):
    hits (field f) m={x,y} ∧ ((field f).nest m).encard=2:=by
  have hv:=hit_count hm hh ((field_trace ..).trans_ne ht)
  have he:({x,y}:Set ℝ).encard=2:=encard_pair hn
  have ha:({x,y}:Set ℝ)⊆hits (field f) m:=pair_subset hx hy
  exact ⟨((toFinite _).eq_of_subset_of_encard_le ha ((hv.trans h).trans_eq he.symm)).symm,
    le_antisymm h ((he.symm.trans_le (encard_le_encard ha)).trans hv)⟩
end Chambers.Rock