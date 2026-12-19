import AscendValeTag261
import AscendValeWind261
import AscendBasinLand261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Peak (tail tail_le)
open Shelf (grade)
variable {f : Coeff} {b : Bool}

def dock (f : Coeff) (b : Bool) : Set Patch :=
  {z | JoinedIn U f (model (form z)) ∧ Win (form z) ∧ side (form z) b}

structure Gate (f : Coeff) (b : Bool) (p : Params) : Prop extends Mark p where
  enters : code p∈closure (dock f b)

theorem Gate.closed {ι : Type*} {l : Filter ι} [NeBot l] {v : ι → Params}
    (h : Index p) (ht : Tendsto (fun n => code (v n)) l (𝓝 (code p)))
    (hg : ∀ᶠ n in l,Gate f b (v n)) : Gate f b p := by
  have ha := Area.closed h ht (hg.mono fun n hn => hn.toMark.toArea)
  have hv := ((params_cont (v:=code p) h ha.pos).1.tendsto.comp ht)
  have hh : p.α=0 := tendsto_nhds_unique hv (tendsto_const_nhds.congr' (hg.mono fun n hn => hn.pole.symm))
  exact ⟨⟨ha,hh⟩,isClosed_closure.mem_of_tendsto ht (hg.mono fun _ hn => hn.enters)⟩

theorem gate_of {l : Filter ℕ} [NeBot l] {u : ℕ → Params} (h : Mark p)
    (ht : Tendsto (fun n => code (u n)) l (𝓝 (code p)))
    (hs : ∀ᶠ n in l,JoinedIn U f (model (u n)) ∧ Win (u n) ∧ side (u n) b) : Gate f b p :=
  ⟨h,mem_closure_of_tendsto ht hs⟩

theorem pick_side (h : Win p) : ∃ b,side p b := by
  rcases h.2.1.ne.lt_or_gt with hq|hq
  · refine ⟨false,0,⟨le_rfl,zero_le_one⟩,?_⟩
    have hp := h.2.1.pos
    have hk := h.2.1.t_pos
    simp only [well,zero_pow (by decide : 4≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),
      mul_zero,sub_zero,zero_add,FourCycles.Confinement.c₂]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq (sq_pos_of_pos hp)) (sq_pos_of_pos hk)
  apply h.2.1.choose_side hq
  exact fun x hx hd => (regular_iff _).mp h.1 (.inl ⟨x,hx,.inl hd⟩)

theorem dock_of (h : Parcel) (hm : Mark h.chart)
    (hs : ∀ n,JoinedIn U f (model (h.v n)) ∧ Win (h.v n)) : ∃ b,Gate f b h.chart := by
  have ht : ∀ᶠ n in tail,side (h.v n) true ∨ side (h.v n) false := by
    apply Eventually.of_forall
    intro n;obtain ⟨b,hb⟩ := pick_side (hs n).2
    cases b
    · exact .inr hb
    exact .inl hb
  have g {b : Bool} (hv : ∀ᶠ n in tail,side (h.v n) b) : Gate f b h.chart :=
    gate_of hm (h.fields.mono_left tail_le) (hv.mono fun n hn => ⟨(hs n).1,(hs n).2,hn⟩)
  rcases tail.eventually_or.mp ht with ht|ht
  · exact ⟨true,g ht⟩
  exact ⟨false,g ht⟩

theorem indefinite_dock (h : Win p) (hq : 0<p.q) (hc : 0<p.C) :
    ∃ b q,Gate (model p) b q ∧ q.q=p.q ∧ 0<q.C := by
  obtain ⟨u,hu,_⟩ := indefinite_weak h hq hc
  obtain ⟨b,hb⟩ := dock_of u.toParcel hu fun n => ⟨(u.present n).joins,(u.present n).won⟩
  refine ⟨b,u.chart,hb,?_,?_⟩
  · exact tendsto_nhds_unique u.fields.fst_nhds.fst_nhds
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (u.present n).index.symm))
  exact lt_of_le_of_ne (ge_of_tendsto u.fields.fst_nhds.snd_nhds
    (Eventually.of_forall fun n => ((u.present n).force hc).le)) hu.force.symm

end Chambers.Ascend.Basin.Vale
