import DuplexPortJoin261
import SecRow261

/-! Existence of both marked dual rows, by detuning a
repelling weak mark. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open Offset (Raw)
open Chambers.Affine
open Two (model asRaw Bay spec)
variable {p : Params} {m n : Plane} {r : Raw}

theorem available : ∃p,Alive p := by
  let p : Params := ⟨1/2,-2,2,0,0⟩
  have hp : Bay p := by constructor <;> norm_num [p,Params.k]
  obtain ⟨h,ht⟩ := low hp (by norm_num [p,Params.k]) 0
  obtain ⟨s,hs⟩ := (h.south (h.first (h.gt.mpr ht))).exists
  exact ⟨_,hs⟩

theorem Pair.exact (v : Pair p m) (h : Strong p m) : (sizes (model p) m).2=2 := by
  obtain ⟨b,hb,hd,_⟩ := v.domain h.toBay h.trace
  change ((field (model p)).nest m).encard=2
  rw [spec]
  apply le_antisymm _ (v.count h.trace.ne)
  apply (ENat.lt_add_one_iff (by simp : (2:ℕ∞)≠⊤)).mp
  norm_num
  exact lt_of_not_ge (ChamberInputs.DriveTest.sink_count hb hd h.high)

theorem compulsory (h : Ends r m n) (hf : r.make∈U) (hb : r.B≠0) (hm : 0<tr r.make m)
    (hn : 0<tr r.make n) : (sizes r.make m).2=1 := by
  change ((field r.make).nest m).encard=1
  have hc := h.strict hb hm hn.le
  apply le_antisymm
  · rw [Tests.spec] at hc ⊢
    exact encard_le_one_iff_subsingleton.mpr (hc.subsingle h.high)
  obtain ⟨G,hg,hs⟩ := carries_iff.mp (h.forced hm)
  exact one_le_encard_iff_nonempty.mpr ⟨G,Return.orbit_isolated (nonneutral hf) hg,(field_eval _ _).trans h.top,hs⟩

theorem picture (h : Ends r m n) (hm : 0<tr r.make m) (hn : 0<tr r.make n) :
    profile r.make=(1,0,2,0) := by
  have hd : delta r.make=(1-r.q)^2*(r.B^2+4*(1-r.q)*r.C) := by simp [delta,Binary.delta,Raw.make];ring
  have ha : angularTag r.make=1 := ite_eq_right (by
    change ¬0<delta r.make
    rw [hd];exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h.gap.le).not_gt)
  have hmn : m≠n := fun hh => (h.low.trans h.high).ne (congrArg Prod.snd hh.symm)
  have hs : Zeros.sources r.make={m,n} :=
    Subset.antisymm (fun _ hz => h.list _ hz.1) (pair_subset ⟨h.top,h.dm,hm⟩ ⟨h.bot,h.dn,hn⟩)
  have he : Zeros.saddles r.make=∅ := eq_empty_iff_forall_notMem.mpr (fun z hz => (h.pos z hz.1).not_gt hz.2)
  have ht : Zeros.sinks r.make=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨hz,_,ht⟩
    rcases h.list z hz with rfl|rfl
    · exact hm.not_gt ht
    exact hn.not_gt ht
  rw [profile,Zeros.counts,ha,hs,he,ht,ncard_empty,ncard_pair hmn]

def tag (k : ℕ∞) : Profile × ℕ∞ × ℕ∞ := ((1,0,2,0),3,k)

theorem rows (h : Ends r m n) (hf : r.make∈U) (hb : r.B≠0) (hm : 0<tr r.make m)
    (hn : 0<tr r.make n) (ht : (sizes r.make n).2=2) :
    ∃x y : Dual.Fields 1,Hopf.row x=tag 1 ∧ Hopf.row y=tag 2 := by
  have hu := compulsory h hf hb hm hn
  have hc := h.counts
  rw [ht,hu] at hc
  norm_num at hc
  have h₁ : sizes r.make m=(3,1) := Prod.ext hc hu
  have h₂ : sizes r.make n=(3,2) := Prod.ext hc ht
  have hg := picture h hm hn
  have hs : sigma r.make=1 := ite_eq_left (congrArg Prod.fst hg)
  have ha := occupied_iff.mpr (show (sizes r.make n).2≠0 by rw [ht];norm_num)
  have ha' : CW r.make n := CW.of_focus (occupied_focus ha).2 (clockwise_sign ha (by simpa [jac,Raw.make] using h.low))
  obtain ⟨y,hy⟩ := Hopf.center_row hf ha hn ha' hs (show unequalCounts (sizes r.make n) by rw [h₂];norm_num [unequalCounts])
  have he := (sizes_reflect r.make m).symm.trans h₁
  have ha := occupied_iff.mpr (show (sizes (reflect r.make) (flipY m)).2≠0 by rw [he];norm_num)
  have ha' : CW (reflect r.make) (flipY m) := CW.of_focus (occupied_focus ha).2 (by
    apply clockwise_sign ha;simpa [jac,Raw.make,reflect,flipY] using h.high)
  obtain ⟨x,hx⟩ := Hopf.center_row ((reflect_U _).mpr hf) ha (by rwa [reflect_tr]) ha' ((sigma_reflect _).trans hs)
    (show unequalCounts (sizes (reflect r.make) (flipY m)) by rw [he];norm_num [unequalCounts])
  rw [SecWeak.profile_flip,he,hg] at hx
  rw [h₂,hg] at hy
  exact ⟨x,y,hx,hy⟩

theorem realizes : ∃x y : Dual.Fields 1,Hopf.row x=tag 1 ∧ Hopf.row y=tag 2 := by
  obtain ⟨p,m,h,⟨v⟩⟩ := available
  obtain ⟨n,he,hn⟩ := h.ends
  have hh := Parity.opp_joined (p:=asRaw p) (v.valid h)
  refine rows he.opp hh.target_mem one_ne_zero ?_ ?_ ?_
  · rw [opp_tr];exact neg_pos.mpr hn
  · rw [opp_tr];exact neg_pos.mpr h.cold
  rw [←Parity.opp_sizes]
  exact v.exact h
end Chambers.Fence.Port