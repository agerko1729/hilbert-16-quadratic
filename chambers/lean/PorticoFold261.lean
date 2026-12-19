import PorticoBank261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Local
open Hinge.Pier (Yard)
open FourCycles.Confinement (HasRay ZeroTrace Signed)
open RootsChart
open FourCycles.Confinement.Hopf (Half)
open FourCycles.Focus.General (D4 D6 D8 mode)
variable {H:Signed (field f) 0} {B:Half H} {r s:ℝ} {u:Data}
open Data (model score)
variable {z:Data} {e:ℝ} {d:Coeff}
abbrev Drop:=Coeff×(ℝ×ℝ)
def index (z:Data) (v:Drop) (e:ℝ):Leaf:=(glide z v.1 e v.2.1,v.2.2)
lemma si:ContDiff ℝ ω (uncurry (index z)):=by unfold index uncurry glide shunt;fun_prop
def swift (K:Leaf→ℝ) (z:Data) (v:Drop) (e:ℝ):=fderiv ℝ K (index z v e) (shunt z e,0)
lemma timed {K:Leaf→ℝ} (h:DifferentiableAt ℝ K (index z (g,t,x) e)):
    HasDerivAt (fun s=>K (glide z g e s,x)) (swift K z (g,t,x) e) t:=
  h.hasFDerivAt.comp_hasDerivAt t ((lining e t).prodMk (hasDerivAt_const _ x))
lemma flutter (H:Signed (field f) 0):ContDiffAt ℝ 1 (uncurry (swift (front H) z)) ((f,0,0),0):=by
  have h:AnalyticAt ℝ (fun q:Drop×ℝ=>fderiv ℝ (front H) (index z q.1 q.2)) ((f,0,0),0):=
    (an_front H).fderiv.comp_of_eq si.contDiffAt.analyticAt (by simp [index,glide_zero])
  have hv:ContDiff ℝ 1 (fun q:Drop×ℝ=>((shunt z q.2,0):Leaf)):=by unfold shunt;fun_prop
  exact h.contDiffAt.clm_apply hv.contDiffAt
lemma forward (f:Coeff) (t:ℝ):feather ((f,0),t)=(f+t • eye,0):=by
  refine Prod.ext ?_ rfl
  funext i;fin_cases i <;>simp [feather,shift,Hopf.drift,eye]
lemma central {K:Leaf→ℝ} (h:DifferentiableAt ℝ K (f,0)):
    HasDerivAt (fun t=>K (feather ((f,0),t))) (fderiv ℝ K (f,0) (eye,0)) 0:=by
  simp_rw [forward]
  have hg:=(((hasDerivAt_id' (0:ℝ)).smul_const eye).const_add f).prodMk (hasDerivAt_const (0:ℝ) (0:ℝ))
  rw [one_smul] at hg
  exact h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp)
lemma gust {K:Leaf→ℝ} (h:ContDiffAt ℝ 1 (uncurry (swift K z)) ((f,0,0),0))
    (he:0<fderiv ℝ K (f,0) (eye,0)):
    ∀ᶠv:Drop×ℝ in 𝓝 ((f,0,0),0),0<v.2→swift K z v.1 v.2<swift K z v.1 0:=by
  let A:=fderiv ℝ K (f,0)
  let L:=fun v:Drop×ℝ=> -swift K z v.1 v.2
  have hl:ContDiffAt ℝ 1 L ((f,0,0),0):=h.neg
  have hv (t:ℝ):L ((f,0,0),t)=t*A (eye,0)-A (Data.delta z,0):=by
    unfold L swift index;rw [glide_zero]
    rw [show ((shunt z t,0):Leaf)=(Data.delta z,0)-t • (eye,0) by simp [shunt],map_sub,map_smul]
    simp only [A,smul_eq_mul];ring
  have hd:0<deriv (fun t=>L ((f,0,0),t)) 0:=by
    simp_rw [hv]
    rw [(((hasDerivAt_id' (0:ℝ)).mul_const _).sub_const _).deriv,one_mul];exact he
  exact (advance hl hd).mono fun _ h ht=>neg_lt_neg_iff.mp (h ht)
lemma gale (H:Signed (field (model u)) 0):
    ∀ᶠv:Drop×ℝ in 𝓝 ((model u,0,0),0),0<v.2→swift (front H) z v.1 v.2<swift (front H) z v.1 0:=by
  refine gust (flutter H) ?_
  rw [(central (an_front H).differentiableAt).unique (shift_rate H (weak u) Data.zero)]
  exact (weak u).Tpos
lemma breeze (h:Quill u) (hz:score z<0) (H:Signed (field (model u)) 0):
    ∀ᶠv:Plane in 𝓝 (0,0),swift (front H) z (model u,v) 0≤0:=by
  let L:=fun v:Plane=>index z (model u,v) 0
  have hc:Continuous L:=by unfold L index glide;fun_prop
  have hp:L (0,0)=(model u,0):=by simp [L,index,glide_zero]
  have hm:Tendsto L (𝓝 (0,0)) (𝓝 (model u,0)):=hp ▸ hc.tendsto (0,0)
  have ht:ContDiffAt ℝ 1 (rest H 1) (model u,0):=by
    have ht:Chain 1 (front H) (fun _ _=>0) (fun _ _=>0) (model u):=
      ⟨fun _=>(an_front H).contDiffAt,fun _ _ _=>contDiffAt_const,fun _ _ _=>contDiffAt_const,fun _ _=>rfl,fun _ _=>rfl⟩
    exact ht.smooth_rem le_rfl 1
  have hi:ContinuousAt (fun v:Plane=>swift (rest H 1) z (model u,v) 0) (0,0):=
    ((ht.continuousAt_fderiv one_ne_zero).comp_of_eq hc.continuousAt hp).clm_apply continuousAt_const
  have hs:=skim h hz H
  have he:swift (rest H 1) z (model u,0,0) 0<0:=by
    have hj:=timed (z:=z) (e:=0) (g:=model u) (t:=0) (x:=0) (hp.symm ▸ ht.differentiableAt one_ne_zero)
    have ha:=((hasDerivAt_id' (0:ℝ)).mul_const (Hopf.pref (mark (model u)) 2*score z/8)).congr_of_eventuallyEq (hs.mono fun _ h=>h.1)
    rw [hj.unique ha,one_mul]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Hopf.pref_pos _ _ (weak u)) hz) (by norm_num)
  filter_upwards [hi.eventually_lt_const he,hm.eventually (an_front H).eventually_analyticAt,hm.eventually (ht.eventually (by simp)),
    (continuous_fst.tendsto ((0,0):Plane)).eventually (eventually_eventually_nhds.mpr hs)] with v hv hf hd hs
  have hn: (fun t=>front H (glide z (model u) 0 t,v.2))=ᶠ[𝓝 v.1] fun t=>v.2^2*rest H 1 (glide z (model u) 0 t,v.2):=hs.mono fun _ h=>h.2 _
  have hk:=timed (g:=model u) (z:=z) (t:=v.1) (x:=v.2) (e:=0) hf.differentiableAt
  have hr:=timed (g:=model u) (z:=z) (t:=v.1) (x:=v.2) (e:=0) (hd.differentiableAt one_ne_zero)
  rw [hk.unique ((hr.const_mul _).congr_of_eventuallyEq hn)]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hv.le
end Local
end Chambers.Portico
