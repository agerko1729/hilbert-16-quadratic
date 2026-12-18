import AscendTerraceDock261

/-! At a grounded endpoint the old outer crossing has
not escaped. The trace sheet contains genuine separated
negative, positive, negative tests. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Bautin.Sky (Flight)
variable {p : Params} {u : Base} {E : ℝ}

theorem FullBox.frontal {B : FourCycles.Positive.Profile} (h : FullBox p B)
    (hp : LargerSide p) (hs : Short p) (hh : height p (base p)=0) : Focused p := by
  have he : p.field.eval (vertex p)=0 := by
    have hv : p.xNull p.A= -p.t := by rw [p.xNull_eq];field_simp [hp.pos.ne']
    rw [vertex,←hv,p.field_nullcline hp.pos.ne',height_eq hp.hp,hh];rfl
  have hz : p.α=0 := by simp [Params.α,height_eq hp.hp,hh]
  exact ⟨⟨hp.hp,hp.left,sub_pos.mpr hp.right,hz,hp.theta,h.beta⟩,
    (h.cap_zero hp hs.soft he le_rfl).2⟩

structure TwinTest (p : Params) : Prop where
  range : LargerSide p
  focus : Focused p
  pure : Bautin.Sky.Pure (model p)
  clear : ¬circuit (model p)
  first : Hopf.first (model p) (vertex p)<0
  tests : ∃ L X R, Dip p (vertex p) L X ∧ Span p (vertex p) X R

theorem Dock.twins (d : Dock p E u) (hp : LargerSide p) : TwinTest (fit p u) := by
  obtain ⟨ha,hu,hH,⟨m,L,R,hw⟩,hc,hc'⟩ := d
  have hq := larger_fit hp (hp.pos.trans_le ha)
  obtain ⟨v,hv,ht⟩ := mem_closure_iff_seq_limit.mp hu
  choose a ha' using fun n => (hv n).2.2.2.2
  let w (n : ℕ) := (ha' n).some
  have hq' (n : ℕ) := larger_fit hp (hp.pos.trans_le (hv n).1)
  have hb' (n : ℕ) := (hv n).2.2.2.1
  obtain ⟨B₀,hs⟩ := (w 0).full_box (hq' 0) (hb' 0)
  obtain ⟨z,φ,hφ,hz⟩ := mark_subseq ht hq.infinity (fun n => (w n).low.zero)
  have hy := ht.comp hφ.tendsto_atTop
  have hh := compact_wideEligible hp hu
  have hg : ∃ B, FullBox (fit p u) B := by
    obtain ⟨s,hs',he⟩ := hh
    obtain ⟨h₁,_,h₃,h₄,_,_,h₅⟩ := hs'
    have ha := hp.pos.trans_le h₁
    have hr := ha.trans_le h₃
    have h₂ : 0<s.2.2 := by nlinarith [show 0<FourCycles.One.index p from hs.idx]
    let a : FourCycles.Positive.Profile := { B₀ with
      A:=s.1,ρ:=s.2.1,S:=s.2.2,A_pos:=ha,ρ_pos:=hr,S_pos:=h₂ }
    rw [←he]
    have h' : FourCycles.Positive.Represents (fit p (lift p s)) a := by
      refine ⟨hs.q,rfl,?_⟩
      intro y
      rw [factors hp.hp s ha y,show -p.θ=a.u from hs.toRepresents.u_eq.symm]
    refine ⟨a,h',h₃,h₄,?_⟩
    split at h₅
    · rename_i hi
      exact .inl ⟨h',hi,h₅.1,h₃,h₄,h₅.2⟩
    · rename_i hi
      exact .inr ⟨le_of_not_gt hi,h₅⟩
  obtain ⟨B,hB⟩ := hg
  obtain ⟨hl,hz',hg⟩ := projection_larger hB hq hy hz
    (fun n => hq' (φ n)) (fun n => hb' (φ n)) (fun n => w (φ n))
  have heq : m=z := (hB.split_zero hq hl hz' hg hw.he).resolve_left hw.hy.not_gt
  subst z
  have hr : ∀ᶠ n in atTop, R<(w n).r := by
    filter_upwards [ht.eventually (hw.keep hq)] with n hn
    obtain ⟨b,hb⟩ := hn
    have hh := ((w n).larger_well (hq' n) (hb' n)).unique b hb.hy hb.he
    subst b
    have hα := (wide_alpha (hq' n)).mp ((w n).larger_source (hq' n)).2
    exact (hb.strong (hq' n) hα).high _ (hq' n) (hb' n)
  have hf := ((fit_cont p).continuousAt.tendsto.comp hy).mono_left WideLast.tail_le
  obtain ⟨r,hr',hc''⟩ := roof_limit_ray hf (hz.mono_left WideLast.tail_le)
    hB hq hl hw.he hg hc (fun n => (w (φ n)).high)
  have hu := ge_of_tendsto hr' (((hφ.tendsto_atTop.eventually hr).mono (fun _ h => h.le)).filter_mono WideLast.tail_le)
  have hL := (hw.ret _ ⟨le_rfl,hw.lt.le⟩).pos
  have hh := hc''.resolve_left (fun he => ((hL.trans hw.lt).trans_le hu).ne' he.1)
  obtain ⟨r',hr'',hd,hret⟩ := Last.right_window hh ⟨hL,hw.lt.le.trans hu⟩ hw.neg.ne
  have hQ := hB.frontal hq hl hH
  have heq : vertex (fit p u)=m := (hB.split_zero hq hl hw.he hg hQ.zero).resolve_left hq.pos.not_gt
  have hc : ¬circuit (model (fit p u)) := fun h =>
    (hq.circuit_emits (hB.pure hq hl) h).elim hc hc'
  have hz' : Hopf.first (model (fit p u)) (vertex (fit p u))<0 := by
    by_contra! hn
    obtain ⟨_,_,hr,h₁⟩ := hw.repeller
    exact (hQ.falls hn hr).not_ge h₁
  refine ⟨hq,hQ,hB.pure hq hl,hc,hz',L,R,r',?_⟩
  rw [heq]
  have hrL := hw.lt.trans_le hu
  refine ⟨hw,hu.trans_lt hr'',fun t ht => hret _ ⟨hw.lt.le.trans ht.1,ht.2⟩,hw.pos,?_⟩
  obtain ⟨a',he,hs,_,huniq⟩ := branch (p:=p) (v:=u) hq.hp.2.2.2 hw.hy hw.he
    (hB.cap_zero hq hl.soft hw.he hg).2
  have hzero : (fit p u).field.eval (a' u)=0 := by rw [he];exact hw.he
  have hret' : ∀ t∈Icc L r',HasRay (fit p u).field (a' u) t := by rw [he];exact hret
  have hval := fixed_ray hs (hret' r' ⟨(hrL.trans hr'').le,le_rfl⟩) hzero
  have hseq := hy.mono_left WideLast.tail_le
  have hs' := (hy.prodMk_nhds hz).mono_left WideLast.tail_le
  have hupper : ∀ᶠ n in (WideLast.tail : Filter ℕ),
      FourCycles.Confinement.delta (fit p (v (φ n))).field (a' (v (φ n))) r'≤0 := by
    filter_upwards [hseq.eventually (fixed_band hs hret' hzero),hs'.eventually huniq,
      hr'.eventually (Ioo_mem_nhds hrL hr'')] with n hret he hr
    have he' := he (w (φ n)).low.zero
    change a' (v (φ n))=a (φ n) at he'
    simp only [Function.comp_apply,he'] at hret ⊢
    exact ((w (φ n)).larger_outside (hq' _) (hb' _) hr.2
      (fun t ht => hret _ ⟨hr.1.le.trans ht.1,ht.2⟩)).le
  have hval' := le_of_tendsto (hval.tendsto.comp hseq) hupper
  rw [he] at hval'
  exact hval'.lt_of_ne hd

end Chambers.Ascend