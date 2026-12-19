import SkiesCoastStable261
import SkiesCoastLine261
open Set
noncomputable section
namespace Chambers.Skies.Median.Coast
open Chambers.Affine Trine Chart Wheel
variable {w:Data} (h:w.Roots)
def Tame (w:Data):=Tests.Ceiling (field w.f) w.q ∧ Sct.Stable (field w.f) w.q
include h
theorem Tame.of_strict (he:Fence.Strict (field w.f) w.q):Tame w:=by
  refine ⟨?_,fun _=>he.clean⟩
  rw [h.spec] at he ⊢;exact Tests.Narrow.ceiling (he.subsingle (center_level h))
theorem Tame.of_expels (he:Sct.Expels (field w.f) w.q):Tame w:=by
  refine ⟨?_,fun _=>he.clean⟩
  rw [h.spec] at he ⊢;exact Tests.Narrow.ceiling (he.subsingle (center_level h))
omit h in
theorem Tame.of_shore {p:Pole w} (he:p.Shore) (ha:0<p.σ*w.m) (ht:0<p.σ*tr w.f w.q):Tame w:=
  ⟨he.ceiling ha ht,he.stable ha ht⟩
theorem Tame.no_cycle (hh:¬∃G,Binest.Circle w.f w.q G):Tame w:=
  Tame.of_strict h (fun G hG _ _ hP=>(hh ⟨G,hP.1,hG,h.zn.2.1⟩).elim)
theorem Tame.sink (ht:tr w.f w.q<0) (he:w.m≠0):Tame w:=by
  rcases le_or_gt 0 (test w) with hu|hu
  · exact Tame.of_expels h (expels h ht hu)
  rcases lt_or_gt_of_ne he with hm|hm
  swap;exact Tame.of_expels h (Coast.sink h ht hm)
  by_cases hh:∃G,Binest.Circle w.f w.q G
  swap;exact Tame.no_cycle h hh
  obtain ⟨G,hc⟩:=hh
  have hf:=hc.focus;rw [Node.Focus,trace_jac,determinant_jac] at hf
  obtain ⟨p,hp,hv⟩:=low h hf (lower_test h hc hu.le)
  exact Tame.of_shore hv (by simpa [hp] using hm) (by simpa [hp] using ht)
theorem Tame.source (ht:0<tr w.f w.q) (he:0<w.m):Tame w:=by
  rcases le_or_gt 0 (test w) with hu|hu
  · exact Tame.of_strict h (contracts h hu ht.le (.inr he.le))
  rcases le_or_gt (hi w).δ 0 with hv|hv
  · exact Tame.of_strict h (apart h ht hu.le hv)
  by_cases hh:∃G,Binest.Circle w.f w.q G
  swap;exact Tame.no_cycle h hh
  obtain ⟨G,hc⟩:=hh
  have hf:=hc.focus;rw [Node.Focus,trace_jac,determinant_jac] at hf
  obtain ⟨p,hp,hg⟩:=high h hf hv
  exact Tame.of_shore hg (by simpa [hp] using he) (by simpa [hp] using ht)
theorem excludes (ht:0<tr w.f w.q) (hu:test w≤0)
    (hg:¬Fence.Strict (field w.f) w.q):0<(hi w).δ ∧ (lo w).δ<0 ∧(w.m<0→tr w.f w.s<0):=by
  have ha:0<(hi w).δ:=lt_of_not_ge (fun he=>hg (apart h ht hu he))
  have hi:(lo w).δ<0:=by
    by_contra! he
    exact hg (fun G hs P x hP=>((lower_test h ⟨hP.1,hs,h.zn.2.1⟩ hu).not_ge he).elim)
  exact ⟨ha,hi,fun hm=>lt_of_not_ge (fun he=>hg (close_source h ht hu he hm))⟩
end Chambers.Skies.Median.Coast