import AscendShelfRail261
import AscendShelfBudget261
import AscendShelfCross261

/-! A compact angular descent in the larger saddle
chart rules out an additional chamber carrying
three cycles in a single source nest. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (Flight)
variable {x : U} {p : Params} {L : ℝ} {T : ℝ → ℝ}

theorem closed_approach (hw : LargerSide p) (hT : Continuous T) :
    IsCompact (closure (nest x p L T)) ∧ ∀ v∈closure (nest x p L T),
      Nonempty (Approach x v) ∧ angularGap (form v)=angularGap p ∧ (form v).q≤p.q ∧
        label (form v)∈Icc L (T (form v).q) := by
  obtain ⟨B,hB⟩ := label_bound (x:=x) hw L
  have hu : closure (nest x p L T)⊆hull x p B := by
    apply closure_minimal _ isClosed_closure
    rintro w ⟨hs,he,hq,hl,_⟩
    obtain ⟨h⟩ := hs.track
    exact h.in_hull he hq (hB w h he hq hl)
  refine ⟨(hull_compact hw x B).of_isClosed_subset isClosed_closure hu,fun v hv => ?_⟩
  obtain ⟨hq,he,_⟩ := bed_ok hw (hull_bed hw (hu hv))
  obtain ⟨h⟩ := hull_ok hw (hu hv)
  obtain ⟨z,hz,hs⟩ := mem_closure_iff_seq_limit.mp hv
  have hl := h.label_reg.tendsto.comp hs
  have hd := hT.continuousAt.tendsto.comp hs.fst_nhds.fst_nhds
  exact ⟨⟨h⟩,he,hq.2,ge_of_tendsto hl (Eventually.of_forall fun n => (hz n).2.2.2.1),
    le_of_tendsto_of_tendsto hl hd (Eventually.of_forall fun n => (hz n).2.2.2.2)⟩

theorem minimal (hw : LargerSide p) (hT : Continuous T)
    (hu : ∀ r,angularGap r=angularGap p → Fault r → T r.q<label r)
    (hl : ∀ q∈strip p,L<T q)
    (hb : ∀ v (h : Approach x v),angularGap h.chart=angularGap p → h.chart.q≤p.q →
      Nonempty (Flight h.chart.flipped) → L<label h.chart)
    (hs : (nest x p L T).Nonempty) (hn : (field x).cycles.encard=3) :
    ConnectedComponents.mk x∈Bautin.attached := by
  by_contra hh
  let S := nest x p L T
  have hG : ∀ w∈S,GoodPair x w := fun _ h => h.1
  obtain ⟨hc,he⟩ := closed_approach (x:=x) (L:=L) hw hT
  have hg : Continuous (fun w : Site => w.1.1) := continuous_fst.fst
  obtain ⟨v,hv,hm⟩ := hc.exists_isMinOn (hs.mono subset_closure) hg.continuousOn
  obtain ⟨⟨h⟩,he,hq,hd,hU⟩ := he _ hv
  have h₅ (hz : grade h.chart=0) : Focused.strength h.chart<5 := by
    rcases (show Focused.strength h.chart≤5 from h.frame.size).lt_or_eq with h₅|h₅
    · exact h₅
    exact ((hu _ he (h.fault hh hz h₅)).not_ge hU).elim
  obtain ⟨i,b,hb',hP,hguard⟩ := h.safe hn hv hG h₅
  have hu : ∃ ε : ℝ, 0<ε ∧ ∀ t∈Ioo 0 ε,label (form (glide i b v t))∈Icc L (T (form v).q) := by
    rcases hb' with rfl|⟨hb',hs⟩
    · exact ⟨1,zero_lt_one,fun _ _ => by rw [translated,zero_mul,sub_zero];exact ⟨hd,hU⟩⟩
    have hl : L<label (form v) := hb v h he hq hs
    refine ⟨(label (form v)-L)/b,div_pos (sub_pos.mpr hl) hb',fun t ht => ?_⟩
    rw [translated]
    exact ⟨by linarith only [(lt_div_iff₀ hb').mp ht.2],(sub_le_self _ (mul_pos hb' ht.1).le).trans hU⟩
  obtain ⟨ε,hε,hu⟩ := hu
  obtain ⟨t,ht,hp⟩ := hP.cross h hG hguard hε
  have hh : glide i b v t∈S := ⟨hp,he,hq,hu t ht⟩
  obtain ⟨w,hw,hd⟩ := nudge hh hT hl
  exact hd.not_ge (hm (subset_closure hw))

theorem GoodPair.attached {v : Site} (h : GoodPair x v) (ho : ¬obstacle (form v))
    (hn : (field x).cycles.encard=3) : ConnectedComponents.mk x∈Bautin.attached := by
  let p := form v
  obtain ⟨T,hT,ht,ha⟩ := avoid ho
  obtain ⟨A,hA⟩ := ((show IsCompact (strip p) from isCompact_Icc).image hT).bddBelow
  obtain ⟨B,hB⟩ := back_bound (x:=x) h.2.range
  obtain ⟨L,hL⟩ := exists_lt (min A (min B (label p)))
  obtain ⟨h₁,h₂,h₃⟩ := (show L<A ∧ L<B ∧ L<label p by simpa only [lt_min_iff] using hL)
  exact minimal h.2.range hT ha (fun _ h => h₁.trans_le (hA (mem_image_of_mem _ h)))
    (fun _ k he hq hu => h₂.trans_le (hB _ k he hq hu)) ⟨v,h,rfl,le_rfl,h₃.le,ht⟩ hn

theorem larger_attached {m : Plane} (s : Stack p m) (hp : LargerSide p) (hb : 0≤p.β)
    (hn : (field x).cycles.encard=3) (hj : JoinedIn U x.val (reflect (model p))) :
    ConnectedComponents.mk x∈Bautin.attached := by
  by_contra! hg
  obtain ⟨v,h,ho⟩ := reaches s hp hb hn hj hg
  exact hg (h.attached ho hn)

end Chambers.Ascend.Shelf