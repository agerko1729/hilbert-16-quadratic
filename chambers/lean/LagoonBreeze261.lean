import LagoonBeach261

open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar
abbrev Step:= Bar × Bar × ℝ
variable {X J:Bar} {E:Base}
def slope (X:Bar) (Y:Step):Base:=
  if 0<Y.2.2 then Y.2.2⁻¹ • ((Y.1+Y.2.2 • Y.2.1).base-Y.1.base) else fderiv ℝ base X Y.2.1
theorem smbase (h:X.r≠0):ContDiffAt ℝ 1 base X:=by unfold base A B hh D M m n z r at *;fun_prop
theorem slopes (h:X.r≠0):Tendsto (slope X) (𝓝 (X,J,0)) (𝓝 (fderiv ℝ base X J)):=by
  apply Metric.tendsto_nhds.mpr
  intro a ha
  let c:=a/2/(‖J‖+1)
  have hc:0<c:=by unfold c;positivity
  have he:c*(‖J‖+1)=a/2:=div_mul_cancel₀ _ (by positivity)
  let L:=fun Y:Step=>Y.1+Y.2.2 • Y.2.1
  have ht:Tendsto (fun Y:Step=>(L Y,Y.1)) (𝓝 (X,J,0)) (𝓝 (X,X)):=by
    have hh:Continuous (fun Y:Step=>(L Y,Y.1)):=by unfold L;fun_prop
    simpa [L] using hh.tendsto (X,J,0)
  have hu:Continuous (fun Y:Step=>‖Y.2.1‖):=by fun_prop
  have hv:Continuous (fun Y:Step=>fderiv ℝ base X Y.2.1):=by fun_prop
  filter_upwards [ht.eventually (((smbase h).hasStrictFDerivAt one_ne_zero).isLittleO.bound hc),
    (hu.continuousAt (x:=(X,J,0))).eventually_lt_const (lt_add_one _),
    (hv.tendsto (X,J,0)).eventually (Metric.ball_mem_nhds _ (half_pos ha))] with Y hy hu hv
  have hb:dist (slope X Y) (fderiv ℝ base X Y.2.1)<a/2:=by
    unfold slope;split_ifs with hp
    swap
    · rw [dist_self];exact half_pos ha
    change ‖(L Y).base-Y.1.base-fderiv ℝ base X (L Y-Y.1)‖≤c*‖L Y-Y.1‖ at hy
    rw [show L Y-Y.1=Y.2.2 • Y.2.1 by unfold L;abel,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at hy
    rw [dist_eq_norm]
    apply lt_of_mul_lt_mul_left _ hp.le
    calc
      _=‖Y.2.2 • (Y.2.2⁻¹ • ((L Y).base-Y.1.base)-fderiv ℝ base X Y.2.1)‖:=by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp]
      _≤c*(Y.2.2*‖Y.2.1‖):=by rw [smul_sub,smul_smul,mul_inv_cancel₀ hp.ne',one_smul];exact hy
      _<Y.2.2*(a/2):=by
        have hm:c*‖Y.2.1‖<a/2:=(mul_lt_mul_of_pos_left hu hc).trans_eq he
        linarith only [mul_lt_mul_of_pos_left hm hp]
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hb hv).trans_eq (add_halves _))
def Pressure (P E:Base):=∀ᶠ w:Base×Base×ℝ in 𝓝 (P,E,0),0<w.2.2 → Cut.Sectorial w.1 →
  (∃ K,Guard w.1.W K) → Hold.crossing (w.1+w.2.2 • w.2.1)
def sheltered (X:Bar):=X.Valid ∧ X.base.first<0 ∧ X.sheet.ashore
theorem state.guard (h:X.state f) (ho:(field f).cycles.encard=1):∃K,Guard X.base.W K:=by
  by_contra! he
  have hr:=h.1.site
  apply h.2.2.2.dark ho
  apply hr.free.mp
  have hn:=h.2.1
  rw [h.1.field] at he hn
  exact ⟨hr.harbor.clean (SecWeak.origin ..).2.1 he,hn⟩
theorem advance (hp:Pressure X.base (fderiv ℝ base X J)) (h:X.Clearance) (hf:X.base.first<0) (ho:(field f).cycles.encard=1):
    ∀ᶠ w:Step in 𝓝 (X,J,0),w.1.state f → 0≤w.2.2 →(w.1+w.2.2 • w.2.1).gap →(w.1+w.2.2 • w.2.1).sheltered:=by
  have hi:=h.r.ne'
  have ht:Tendsto (fun w:Step=>(w.1.base,slope X w,w.2.2)) (𝓝 (X,J,0)) (𝓝 (X.base,fderiv ℝ base X J,0)):=
    ((X.cbase hi).tendsto.comp (continuous_fst.tendsto _)).prodMk_nhds ((slopes hi).prodMk_nhds (continuous_snd.snd.tendsto _))
  have hu:Tendsto (fun w:Step=>w.1+w.2.2 • w.2.1) (𝓝 (X,J,0)) (𝓝 X):=by simpa using Keel.cadd.tendsto (X,J,0)
  filter_upwards [ht.eventually hp,hu.eventually h.near,hu.eventually ((X.first_cont hi).eventually_lt_const hf)] with w he hy hn hw ht hg
  have hv:(w.1+w.2.2 • w.2.1).Valid:=⟨hy,hg⟩
  refine ⟨hv,hn,?_⟩
  rcases ht.eq_or_lt with ht|ht
  · simpa only [←ht,zero_smul,add_zero] using hw.2.2.1
  have hh:=he ht (hw.1.field.symm ▸ hw.1.site.sectorial) (hw.guard ho)
  change Hold.crossing (w.1.base+w.2.2 • slope X w) at hh
  simp only [slope,ite_eq_left ht,smul_smul,mul_inv_cancel₀ ht.ne',one_smul,add_sub_cancel] at hh
  rw [hv.field] at hh;exact hv.site.secure hh.1
end Lagoon.Bar
end Chambers.Sct.Inlet
