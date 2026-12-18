import VaultReach261
import OvalOne261
import DuplexCover261

/-! Full component coverage of the sector with one direction at infinity,
two index-positive equilibria, and two cycles about the same equilibrium. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Vault
open Chambers.Affine
open Chambers.Fence.Fact (Shape M)
open Offset (Raw)
variable {u v : Shape} {b c : ℝ}
theorem approach (h : u.Stack b) (hf : u.F b∈U) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), JoinedIn U (u.F b) (along u e) := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr h.west)] with e he
  exact h.join hf ⟨by linarith only [he.2],sub_lt_self _ he.1⟩

theorem together (h : u.Stack b) (k : v.Stack c) (hu : u.F b∈U) (hv : v.F c∈U)
    (hs : sizes (u.F b) M=(2,2)) (ht : sizes (v.F c) M=(2,2)) :
    JoinedIn U (u.F b) (v.F c) := by
  have h' : Warm u := ⟨h.toShelter,h.positive hu hs⟩
  have k' : Warm v := ⟨k.toShelter,k.positive hv ht⟩
  have hv' : Reach u v := h'.join k'
  obtain ⟨e,ha,hb,hj⟩ := ((approach h hu).and ((approach k hv).and hv')).exists
  exact ha.trans (hj.trans hb.symm)

theorem enter {x : sourceFields 1 equalCounts} (h : Pop x.val) (hn : sizes x.val 0=(2,2)) :
    ∃ (u : Shape) (b : ℝ),u.Stack b ∧ u.F b∈U ∧ sizes (u.F b) M=(2,2) ∧ JoinedIn U x.val (-u.F b) := by
  obtain ⟨p,m,n,he,hf,hj|hj⟩ := h.enter x.2.2.2.1.1 (by rw [x.2.2.2.1.2];exact zero_lt_one) x.2.2.2.2.1
  swap
  · exact ((he.two_only hf (hj.2.2.trans hn)).1.not_gt hj.2.1).elim
  have hv := Parity.opp_joined hf
  have ht := orient_joined (true,false) hv
  change JoinedIn U (- -p.make) (-(opp p).make) at ht
  rw [neg_neg] at ht
  have hh := (Parity.opp_sizes p n).symm.trans (hj.2.2.trans hn)
  obtain ⟨u,b,a,hb,hw,_,_,h',hr,_⟩ := Fact.standardize he.opp hv.target_mem
  have hs := hr.symm.trans hh
  exact ⟨u,b,Shape.stack_of_pair hb hw h'.target_mem hs,h'.target_mem,hs,
    (hj.1.trans ht).trans (orient_joined (true,false) h')⟩

theorem row_only {x y : sourceFields 1 equalCounts} (hx : Pop x) (hy : Pop y)
    (h₁ : sizes x 0=(2,2)) (h₂ : sizes y 0=(2,2)) :
    ConnectedComponents.mk x=ConnectedComponents.mk y := by
  obtain ⟨u,a,hu,hr,hs,hj⟩ := enter hx h₁
  obtain ⟨v,b,hv,ht,hh,hk⟩ := enter hy h₂
  have he := orient_joined (true,false) (together hu hv hr ht hs hh)
  exact SecWeak.row_component ((hj.trans he).trans hk.symm)
end Chambers.Fence.Vault