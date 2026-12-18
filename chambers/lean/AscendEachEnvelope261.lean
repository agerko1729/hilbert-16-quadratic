import AscendEachBounds261

/-! The closure of any fixed-homogeneous slice of a
    jointly occupied chamber remains in a compact chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets.OneEach
open FourCycles (Params)
open Bautin (model)
variable {p : Params} {x : U} {v : Base}

def start (p : Params) := p.k/1000
def stop (p : Params) := 1000/p.k
def boundsSet (p : Params) : Set Base :=
  (Icc (start p) (stop p) ×ˢ Icc 0 (4*stop p) ×ˢ Icc 1 4) ∩
    {z | z.1≤z.2.1 ∧ B p*z.2.1*z.2.2≤z.1*J p}

def Interior (x : U) (p : Params) := Strong p ∧ JoinedIn U x.val (model p)
def slice (x : U) (p : Params) : Set Base := {v | Interior x (fit p v)}
def Close (x : U) (p : Params) := base p∈closure (slice x p)

theorem Interior.close (h : Interior x p) : Close x p := subset_closure h

theorem compact_profile (p : Params) : IsCompact (boundsSet p) := by
  have he : IsClosed {z : Base | z.1≤z.2.1} := isClosed_le (by fun_prop) (by fun_prop)
  have hs : IsClosed {z : Base | B p*z.2.1*z.2.2≤z.1*J p} := isClosed_le (by fun_prop) (by fun_prop)
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right (he.inter hs)

theorem envelope : closure (slice x p)⊆lift p '' boundsSet p := by
  refine closure_minimal ?_ ((compact_profile p).image (lift_cont p)).isClosed
  rintro w ⟨h,_⟩
  obtain ⟨b,hb⟩ := h.plank
  refine ⟨(w.1,b.ρ,b.S),⟨⟨⟨h.lower.le,h.upper.le⟩,⟨b.ρ_pos.le,?_⟩,hb.lower,hb.limit.2.le⟩,
    hb.upper,hb.band.cap hb.toRepresents⟩,lift_eq h.toLargerSide.hp hb.toRepresents⟩
  exact hb.limit.1.le.trans (mul_le_mul_of_nonneg_left h.upper.le (by norm_num))

theorem compact_slice {S : Set Base} (h : S⊆slice x p) : IsCompact (closure S) :=
  ((compact_profile p).image (lift_cont p)).of_isClosed_subset isClosed_closure ((closure_mono h).trans envelope)

theorem Close.plank (h : Close x p) : ∃b,Plank p b := by
  obtain ⟨w,_,hw⟩ := mem_closure_iff_nhds.mp h _ univ_mem
  obtain ⟨a,ha⟩ := hw.1.plank
  have hq : 0<p.k := left_k (p:=fit p w) hw.1.toLargerSide
  obtain ⟨s,⟨⟨hs,_,ht⟩,hr,hc⟩,he⟩ := envelope h
  have hi : 0<s.1 := (div_pos hq (by norm_num : (0:ℝ)<1000)).trans_le hs.1
  let b : FourCycles.Positive.Profile := { a with
    A:=s.1,ρ:=s.2.1,S:=s.2.2,A_pos:=hi,ρ_pos:=hi.trans_le hr,S_pos:=zero_lt_one.trans_le ht.1 }
  have hp : LargerSide (fit p (lift p s)) := larger_fit (p:=fit p w) hw.1.toLargerSide hi
  have hb : FourCycles.Positive.Represents (fit p (lift p s)) b := by
    refine ⟨ha.q,rfl,?_⟩
    intro y
    have ha' : LargerSide p := by rwa [he] at hp
    rw [factors ha'.hp s hi y,show -p.θ=b.u from ha.u_eq.symm]
  have hd : Plank (fit p (lift p s)) b := ⟨hb,Duets.band hp hb hc,hr,ht.1⟩
  rw [he] at hd
  exact ⟨b,hd⟩

theorem Close.band (h : Close x p) : Band p := h.plank.choose_spec.band
theorem Close.side (h : Close x p) : LargerSide p := h.band.toLargerSide

theorem Close.below (h : Close x p) {y : ℝ} (hy : y∈Ioo 0 p.A) : 0≤p.R y := by
  obtain ⟨v,hv,hl⟩ := mem_closure_iff_seq_limit.mp h
  have he : Continuous (fun u => (fit p u).R y) := by simp only [Params.R,Params.xNull,fit];fun_prop
  apply ge_of_tendsto (he.continuousAt.tendsto.comp hl)
  filter_upwards [hl.fst_nhds.eventually (Ioi_mem_nhds hy.2)] with i hi
  exact ((hv i).1.below ⟨hy.1,hi.le⟩).le

theorem Close.top (h : Close x p) : 0≤p.R p.A := by
  obtain ⟨b,hb⟩ := h.plank
  rw [(Fence.Two.levels hb.toRepresents).1,FourCycles.Positive.Profile.d,hb.A]
  exact mul_nonneg (mul_nonneg b.u_pos.le (sub_nonneg.mpr hb.upper)) (add_pos h.side.pos b.S_pos).le

end Chambers.Ascend.Duets.OneEach