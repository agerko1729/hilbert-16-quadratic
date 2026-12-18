import DuplexTrain261
import DuplexPortShape261

/-! The closure of weak external pulses, viewed from above,
inherits the station bounds proved for triple nests. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Port
open FourCycles (Params)
open Ascend (fit base vertex Stack Box)
open Two (model Bay spec)
variable {p : Params} {v : Ascend.Base} {b : FourCycles.Positive.Profile}

def Stackable (p : Params) := ∃ m, Nonempty (Stack p m)
def detune (p : Params) (s : ℝ) := fit p (offset (base p) s)
@[simp] theorem detune_zero (p : Params) : detune p 0=p := by simp [detune]
theorem detune_cont (p : Params) : Continuous (fun s => model (detune p s)) :=
  (Ascend.fit_cont p).comp (show Continuous (offset (base p)) by unfold offset;fun_prop)
theorem detune_bay (h : Bay p) (s : ℝ) : Bay (detune p s) := ⟨h.q,h.k,h.A,h.gap⟩
theorem Wall.height (h : Wall p) (s : ℝ) : (detune p s).R (detune p s).A=s := by
  rw [Ascend.height_eq (detune_bay h.bay _).range]
  change p.j+s-Ascend.ceiling p p.A p.e=s
  rw [h.focus.ceiling_eq];ring

theorem Wall.south (h : Wall p) (hv : Ready p) : ∀ᶠ s in 𝓝[<] (0:ℝ), Alive (detune p s) := by
  have ht := (detune_cont p).tendsto 0
  rw [detune_zero] at ht
  filter_upwards [(ht.eventually hv).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hs hn
  exact hs _ (detune_bay h.bay _) rfl (by rwa [h.height])

theorem Wall.north (h : Wall p) (hv : Pulse p) : ∀ᶠ s in 𝓝[>] (0:ℝ),Stackable (detune p s) := by
  obtain ⟨a,ha,hs,hh⟩ := h.outline.near
  have ht := (detune_cont p).tendsto 0
  rw [detune_zero] at ht
  have he := ht.prodMk_nhds (hs.tendsto.comp ht)
  rw [ha] at he
  filter_upwards [(ht.eventually hh).filter_mono nhdsWithin_le_nhds,
    (he.eventually (Peak.near hv h.zero)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with s hf hg hp
  have hb := hf _ (detune_bay h.bay s) rfl
  simp only [Peak,Hopf.displacement,spec,Function.comp_apply] at hg
  obtain ⟨L,x,R,hx,hr,hL,hP,hR⟩ := hg
  exact ⟨_,Ascend.positive_pulse hb.toBay.ascend hb.zero hb.high (by rw [←Ascend.height_eq hb.toBay.range,h.height];exact hp)
    hx hr hL hP hR⟩

def cloud (p : Params) := {u : Ascend.Base | p.A≤u.1 ∧ Stackable (fit p u)}
theorem enters (h : Wall (fit p v)) (hv : Pulse (fit p v)) (ha : p.A≤v.1) : v∈closure (cloud p) := by
  have ht := (show Continuous (offset v) by unfold offset;fun_prop).tendsto 0
  rw [off_zero] at ht
  apply mem_closure_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))
  filter_upwards [h.north hv] with s hs
  exact ⟨ha,hs⟩

theorem inherits (h : Bay p) (hb : Box p b) (hv : v∈closure (cloud p)) :
    (∃B,Box (fit p v) B) ∧ Ascend.Short (fit p v) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hv
  have ha : p.A≤v.1 := ge_of_tendsto ht.fst_nhds (Eventually.of_forall (fun i => (hu i).1))
  let E := v.2.1-1
  have hg : v∈Ascend.lift p '' Ascend.body p E := by
    apply ((Ascend.compact_body p E).image (Ascend.lift_cont p)).isClosed.mem_of_tendsto ht
    filter_upwards [ht.snd_nhds.fst_nhds.eventually (Ioi_mem_nhds (show E<v.2.1 by unfold E;linarith))] with i hi
    obtain ⟨ha,m,⟨s⟩⟩ := hu i
    obtain ⟨_,_,_,_,hb,_⟩ := s.profile (Ascend.one_fit h.ascend (h.A.trans_le ha))
    exact hb.inside ha hi.le
  obtain ⟨B,hB⟩ := hb.decode hg
  have hq := Ascend.one_fit h.ascend (h.A.trans_le ha)
  choose a ha' using fun i => (hu i).2
  let w := fun i => (ha' i).some
  obtain ⟨z,φ,hφ,hz⟩ := Ascend.mark_subseq ht hq.infinity (fun n => (w n).low.zero)
  have hy := ht.comp hφ.tendsto_atTop
  obtain ⟨hl,_,_⟩ := Ascend.projection_strict hB hq hy hz
    (fun n => Ascend.one_fit h.ascend (h.A.trans_le (hu (φ n)).1)) (fun n => w (φ n))
  exact ⟨⟨B,hB⟩,hl⟩

theorem Wall.box (h : Wall p) (hv : Pulse p) : ∃B,Box p B := by
  obtain ⟨s,m,⟨w⟩⟩ := (h.north hv).exists
  have hh := detune_bay h.bay s
  obtain ⟨_,_,_,b,hb,_⟩ := w.profile hh.ascend
  exact (inherits hh hb (enters (p:=detune p s) (v:=base p) h hv le_rfl)).1

theorem envelope (h : Bay p) (hb : Box p b) (hv : v∈closure (cloud p))
    (he : (fit p v).R (fit p v).A=0) : Wall (fit p v) ∧ ∃B,Box (fit p v) B := by
  obtain ⟨⟨B,hB⟩,hs⟩ := inherits h hb hv
  exact ⟨wall ⟨h.q,h.k,hB.basic.1,h.gap⟩ he (fun _ hy => hB.opposite hy) hs,B,hB⟩
end Chambers.Fence.Port