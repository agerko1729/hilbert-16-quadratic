import SkiesCoastRoof261
import AscendMixedTurn261
import AscendMixedClock261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Coast.Wind
open Chambers.Affine Trine Chart Wheel
open Chambers.Skies.Median.Coast.Arc (P Q σ sig_sq)
variable {w:Data} {f:Coeff} (h:Wind w f)
theorem sig_ne:σ h.dir≠0:=by cases h.dir <;>norm_num [σ]
include h in
theorem zeros (hw:w.Roots) (a:Plane):vel f a=0↔vel w.f a=0:=by
  rw [h.move]
  have he:(vel w.f a).2=Q a:=hw.transverse _
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero,he]
  by_cases hh:Q a=0 <;>simp [P,mul_eq_zero,h.sig_ne,hh]
include h in
theorem base (hw:w.Roots):(field f).eval w.q=0:=by rw [field_eval,h.zeros hw];exact hw.zn.2.1
include h in
theorem sole (hw:w.Roots) {a:Plane} (ha:1/w.B<a.2) (he:vel f a=0):a=w.q:=by
  rcases hw.every_zero ((h.zeros hw a).mp he) with rfl|he|rfl|rfl
  · rw [w.pole] at ha
    exact (ha.not_ge (one_div_le_one_div_of_le hw.posB hw.hA.le)).elim
  · exact he
  · rw [w.mark] at ha
    exact ((div_neg_of_neg_of_pos (by norm_num :(-1:ℝ)<0) hw.v).not_gt ((one_div_pos.mpr hw.posB).trans ha)).elim
  rw [w.seat] at ha;exact ha.false.elim
theorem spring (hw:w.Roots) {a:Plane} (ha:1/w.B<a.2) (hv:Q a=0):
    ∃u>0,P w a=u*(w.q.2-a.2):=by
  let y:=a.2
  have hy:0<y:=(one_div_pos.mpr hw.posB).trans ha
  have hx:a.1= -1/y:=(eq_div_iff hy.ne').mpr (by change a.1*y+1=0 at hv;linarith only [hv])
  have he:Gain.R w.f (1/y)*y^2=P w a:=by
    unfold Gain.R P vel hom
    rw [show w.f 6=1 from w.param 1,hx]
    dsimp only [y] at *;field_simp;ring
  have hu:1/y<w.B:=(one_div_lt hy hw.posB).mpr ha
  have hg:=mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hw.posK (sub_neg.mpr (hu.trans hw.hA))) (sub_neg.mpr hu)
  have hh:=mul_pos (mul_pos (mul_pos hg (add_pos (one_div_pos.mpr hy) hw.v)) hw.hC) hy
  refine ⟨_,hh,?_⟩
  rw [←he,hw.R₁,w.zenith]
  change _=_*(1/w.C-y)
  field_simp [hw.hC.ne']
include h in
theorem boost (hw:w.Roots) (v:Run f) (hs:1/w.B<(v.a 0).2) (hn:v.a 0≠w.q)
    {s:ℝ} (he:s≠0) (hh:∀t,s*(v.a 0).2≤s*(v.a t).2):0<s*(w.q.2-(v.a 0).2):=by
  have hd (t:ℝ):HasDerivAt (fun t=>s*(v.a t).2) (v.u t*((s*σ h.dir)*Q (v.a t))) t:=by
    apply ((v.dy h t).const_mul s).congr_deriv;ring
  have hv:=((((v.dx h 0).fun_mul (v.dy h 0)).add_const 1).const_mul (s*σ h.dir))
  obtain ⟨h₀,hf⟩:=Ascend.min_gain v.pos hd hh hv
  have hz:Q (v.a 0)=0:=(mul_eq_zero.mp h₀).resolve_left (mul_ne_zero he h.sig_ne)
  obtain ⟨u,hu,hi⟩:=spring hw hs hz
  have he':w.q.2-(v.a 0).2≠0:=by
    intro e;apply hn;apply h.sole hw hs
    rw [h.move,hi,hz,e];simp
  rw [hz,hi] at hf
  have hp:=mul_pos (mul_pos (v.pos 0) ((one_div_pos.mpr hw.posB).trans hs)) hu
  apply lt_of_le_of_ne _ (mul_ne_zero he he').symm
  apply nonneg_of_mul_nonneg_right _ hp
  cases hh:h.dir <;>simp [σ,hh] at hf <;>linarith only [hf]
end Chambers.Skies.Median.Coast.Wind