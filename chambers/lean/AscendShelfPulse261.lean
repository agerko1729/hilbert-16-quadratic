import AscendShelfShort261

/-! At any accessible weak mark, two inner tests
suffice when there is no circuit. The third strict
sign follows from exterior compactness. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Shelf
open FourCycles (Params)
open FourCycles.Confinement (HasRay)
open Bautin (model)
variable {x : U} {v : Site} {L R : ℝ}

def Pulse (v : Site) := ∃ L R,Dip (form v) (vertex (form v)) L R

theorem carries {a : Site → Plane} (hq : 0<v.1.1) (ha : AnalyticAt ℝ a v)
    (s : Dip (form v) (a v) L R) :
    ∀ᶠ w in 𝓝 v, (form w).field.eval (a w)=0 → Dip (form w) (a w) L R := by
  filter_upwards [fixed_band hq ha s.ret s.he,ha.continuousAt.snd.eventually_mem (Ioi_mem_nhds s.hy),
    (fixed_ray hq ha (s.ret _ ⟨le_rfl,s.lt.le⟩) s.he).eventually_mem (Iio_mem_nhds s.neg),
    (fixed_ray hq ha (s.ret _ ⟨s.lt.le,le_rfl⟩) s.he).eventually_mem (Ioi_mem_nhds s.pos)]
      with w hs hy h₁ h₂ he
  exact ⟨he,hy,s.lt,hs,h₁,h₂⟩

theorem Pulse.near (h : Pulse v) (hq : 0<v.1.1) :
    ∀ᶠ w in 𝓝 v, Focused (form w) → Pulse w := by
  obtain ⟨L,R,hs⟩ := h
  exact (carries hq (vertex_good hq) hs).mono fun _ hw h => ⟨L,R,hw h.zero⟩

theorem Pulse.first (h : Pulse v) (hf : Focused (form v)) : Hopf.first (model (form v)) (vertex (form v))<0 := by
  obtain ⟨_,_,s⟩ := h
  obtain ⟨_,_,hr,hh⟩ := s.repeller
  by_contra! hn
  exact (hf.falls hn hr).not_ge hh

namespace Approach
variable (h : Approach x v)

theorem box : ∃ b,FullBox h.chart b := h.frame.box h.height h.strength.1

theorem pure : Bautin.Sky.Pure (model h.chart) := by
  obtain ⟨_,hB⟩ := h.box
  exact hB.pure h.range h.strength.2.1

theorem twins (hc : ¬circuit (model h.chart)) (hp : Pulse v) : TwinTest h.chart := by
  have h₁ := hp.first h.focused
  obtain ⟨L,R,hw⟩ := hp
  obtain ⟨_,hB⟩ := h.box
  have hq : 0<v.1.1 := h.range.left
  obtain ⟨a,he,hs,_,huniq⟩ := branch hq h.range.pos h.focused.zero h.focused.positive
  have hzero : (form v).field.eval (a v)=0 := he.symm ▸ hw.he
  have ha' : ∀ᶠ n in atTop, a (h.z n)=h.a n := by
    filter_upwards [(h.fields.prodMk_nhds h.marks).eventually huniq] with n hn
    exact hn (h.nests n).low.zero
  have hr : ∀ᶠ n in atTop, R<(h.nests n).r := by
    filter_upwards [h.fields.eventually (carries hq hs (he.symm ▸ hw)),ha'] with n hn he
    rw [he] at hn
    have hg := (h.members n).1
    have hα := (wide_alpha hg.1).mp ((h.nests n).larger_source hg.1).2
    exact ((hn (h.nests n).low.zero).strong hg.1 hα).high _ hg.1 hg.2.1.le
  have hf := h.lands.fst_nhds.mono_left WideLast.tail_le
  obtain ⟨r,hr',hc'⟩ := wide_limit_ray hf (h.marks.mono_left WideLast.tail_le)
    hB h.range h.strength.2.1 hw.he le_rfl hc (fun n => (h.nests n).high)
  have hu := ge_of_tendsto hr' ((hr.mono (fun _ h => h.le)).filter_mono WideLast.tail_le)
  have hL := (hw.ret _ ⟨le_rfl,hw.lt.le⟩).pos
  have hh := hc'.resolve_left (fun he => ((hL.trans hw.lt).trans_le hu).ne' he.1)
  obtain ⟨r',hr'',hd,hret⟩ := Last.right_window hh ⟨hL,hw.lt.le.trans hu⟩ hw.neg.ne
  have hrL := hw.lt.trans_le hu
  refine ⟨h.range,h.focused,h.pure,hc,h₁,L,R,r',hw,hu.trans_lt hr'',
    fun t ht => hret _ ⟨hw.lt.le.trans ht.1,ht.2⟩,hw.pos,?_⟩
  have hret' : ∀ t∈Icc L r',HasRay (form v).field (a v) t := by rw [he];exact hret
  have hval := fixed_ray hq hs (hret' r' ⟨(hrL.trans hr'').le,le_rfl⟩) hzero
  have hseq := h.fields.mono_left WideLast.tail_le
  have hupper : ∀ᶠ n in (WideLast.tail : Filter ℕ),
      FourCycles.Confinement.delta (form (h.z n)).field (a (h.z n)) r'≤0 := by
    filter_upwards [hseq.eventually (fixed_band hq hs hret' hzero),ha'.filter_mono WideLast.tail_le,
      hr'.eventually (Ioo_mem_nhds hrL hr'')] with n hret he hr
    rw [he] at hret ⊢
    have hg := (h.members n).1
    exact ((h.nests n).larger_outside hg.1 hg.2.1.le hr.2
      (fun t ht => hret _ ⟨hr.1.le.trans ht.1,ht.2⟩)).le
  have hval' := le_of_tendsto (hval.tendsto.comp hseq) hupper
  rw [he] at hval'
  exact hval'.lt_of_ne hd

end Approach
end Chambers.Ascend.Shelf