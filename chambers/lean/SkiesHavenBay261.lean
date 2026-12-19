import SkiesHavenPress261
import AscendBasinArea261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Pole.Shore
open Chambers.Affine Trine
open FourCycles (Params)
variable {w:Data} {p:Pole w} (h:p.Shore)
include h
open Ascend.Basin (Area)
theorem harbor (ho:p.σ=1) (hm:w.m<0) (ht:0<tr w.f w.q) (hs:tr w.f w.s<0)
    (hg:¬Fence.Strict (field w.f) w.q):Area h.par:=by
  by_contra hn
  apply hg
  apply h.pull_expels ho
  intro G hG P x hP
  by_contra! he
  have hz:=h.zero h.h.zn.2.1
  obtain ⟨v,hv,_,hr⟩:=FourCycles.periodic_orbit_mark hP.1
  rw [←hr _ hz hG] at hv
  have hw:h.par.field.attractingFocus (h.val w.q):=⟨hv,h.trace_top (by simpa [ho] using ht)⟩
  have hp:=h.small_direction ho hm
  have ha:=h.front_pos ho ht
  have hb:=(h.back_pos ho hs).le
  have hk:=ChamberInputs.smaller_sink hp ha hb hw h.top hG hP he
  obtain ⟨hu,hj⟩:=ChamberInputs.smaller_residues hp ha hb hw h.top hG hP he
  exact hn (Ascend.Basin.deep hk hu (fun _=>hj.le))
end Chambers.Skies.Median.Pole.Shore
namespace Chambers.Skies.Median.Coast.Gust
open Trine Chambers.Affine
variable {w:Data}
def Bay (w:Data):=∃(p:Pole w) (h:p.Shore),p.σ=1 ∧ Ascend.Basin.Area h.par
theorem serious (h:w.Roots) (ht:0<tr w.f w.q) (hu:test w≤0) (hm:w.m<0)
    (hg:¬Fence.Strict (field w.f) w.q):Bay w:=by
  obtain ⟨hd,_,hs⟩:=excludes h ht hu hg
  have hf:Turns w:=by
    by_contra! he
    exact hg (fun G hs P x hP=>(he (by
      have hv:Binest.Circle w.f w.q G:=⟨hP.1,hs,h.zn.2.1⟩
      simpa only [Turns,Node.Focus,Affine.trace_jac,Affine.determinant_jac] using hv.focus)).elim)
  obtain ⟨p,ho,hh⟩:=high h hf hd
  exact ⟨_,hh,ho,hh.harbor ho hm ht (hs hm) hg⟩
theorem source_bay (h:Backing 2 1 w):Basis 1 w.f ∨ Bay w:=by
  rcases lt_or_ge w.m 0 with he|he
  swap; exact .inl (source_heated h he)
  refine .inr (serious h.1.h (by simpa using h.2.2) h.2.1.le he ?_)
  intro hn
  rw [h.1.h.spec] at hn
  have ha:=hn.subsingle (center_level h.1.h)
  rw [←h.1.h.spec] at ha
  have ha:(sizes w.f w.q).2≤1:=encard_le_one_iff_subsingleton.mpr ha
  rw [h.1.size] at ha;norm_num at ha
end Chambers.Skies.Median.Coast.Gust