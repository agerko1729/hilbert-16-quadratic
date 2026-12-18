import WallMax261
import ExactTwoBounds261
/-! All one-direction single-nest chambers are covered. Only the
    single-nest count with three directions at infinity remains. -/
namespace Chambers.Sct.Hold
theorem angular {f:Coeff} {m r s z:ℝ} (h:Stop f (Wall.form m r s z) r)
    (hs:(Wall.form m r s z).first<0):lock f:=by
  obtain ⟨p,hp,hm,hr,hd,hv,hj⟩:=Wall.decode h
  have he:p.base z=Wall.form m r s z:=by rw [Wall.Params.base,hm,hr,hd]
  have ht:Stop f (p.base z) p.r:=by rwa [he,hr]
  have hh:(p.base z).first<0:=by rwa [he]
  have hk:p.Core:=⟨hp,hv,hj⟩
  exact (hk.track ht hh).arrives (hp.signEq.mp hh) ht.edge
theorem finish:doubles:=by
  intro f P r h hs he
  have hp:=Wall.back h.root he
  apply angular (m:=Rich.m P r) (r:=r) (s:=P.a-1+r*Rich.m P r) (z:=P.z)
  · rwa [←hp]
  rwa [←hp]
end Chambers.Sct.Hold
namespace Chambers
open Chambers.Affine
theorem one_nest_centered_plus:countOne 1=13:=Sct.Hold.one_of_doubles Sct.Hold.finish
theorem one_nest_plus:plusCount equalCounts=13:=(count_plus equalCounts).symm.trans one_nest_centered_plus
theorem exact_iff_one_centered:ExactCount ↔ countOne (-1)≤34:=by
  rw [exact_iff_two_centered,one_nest_centered_plus];simp only [le_refl,true_and]
theorem exact_iff_one:ExactCount ↔ minusCount equalCounts≤34:=by
  rw [exact_iff_two,one_nest_plus];simp only [le_refl,true_and]
theorem reduced_count:B2=125+4*minusCount equalCounts:=by
  rw [normalized_count,one_nest_plus,two_nests_plus,two_nests_minus,countEmpty_exact]
  ring
end Chambers