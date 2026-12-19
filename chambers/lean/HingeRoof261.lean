import HingeProper261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Chambers.Affine
open Offset (Raw)
variable {f g:Coeff} {m z w u v a b:Plane} {M:Matrix2} {p:Raw} {x y r:ℝ}
variable {c:ℝ}
open FourCycles Confinement One.Stable Ascend
open Tests (Ceiling)
variable {n:ℕ}
def Hold (n:ℕ) (f:Coeff) (m:Plane):=∀ᶠq in 𝓝 (f,m),vel q.1 q.2=0→(n:ℕ∞)≤(sizes q.1 q.2).2
theorem Hold.pull (h:Pushes M u f g) (he:Hold n g (act M m+u)):Hold n f m:=by
  have hc:Continuous (fun q:Coeff×Plane=>(change M u q.1,act M q.2+u)):=by
    refine (change_cont continuous_const continuous_const continuous_fst (fun _=>h.nonsingular)).prodMk ?_
    unfold act;fun_prop
  rw [h.unique (change_spec M u f h.nonsingular)] at he
  filter_upwards [(hc.tendsto (f,m)).eventually he] with q hq hn
  have hk:=change_spec M u q.1 h.nonsingular
  rw [hk.sizes_eq q.2]
  exact hq (zero_push hk hn)
theorem Hold.push (he:Hold n f m) (h:Pushes M u f g):Hold n g (act M m+u):=by
  apply pull h.inverse
  rw [act_add,inv_act _ _ h.nonsingular,add_neg_cancel_right]
  exact he
theorem holds (hp:0<n) (ht:(n:ℕ∞)≤((field f).hyperbolicNest m).encard):Hold n f m:=by
  have hv:(0:ℕ∞)<n:=by exact_mod_cast hp
  have hm:occupied f m:=encard_ne_zero.mp ((hv.trans_le ht).trans_le (encard_mono (fun _ h=>h.1))).ne'
  obtain ⟨e⟩:=Retention.continuation (occupied_good hm)
  have hh:=Retention.persists e ht
  have hl:Tendsto (fun v:Coeff×Plane=>FourCycles.Flow.coefficients (field v.1)) (𝓝 (f,m))
    (𝓝 (FourCycles.Flow.coefficients (field f))):=(physical_params.comp continuous_fst).tendsto _
  filter_upwards [hl.eventually hh,hl.eventually e.unique,
    (continuous_snd.tendsto (f,m)).eventually (e.openU.mem_nhds e.memU)] with v hv he hq hh
  rw [←(he v.2 hq).1 ((field_eval ..).trans hh),FourCycles.Flow.field_coefficients] at hv
  exact hv.trans (encard_mono (fun _ h=>h.1))
def Safe (f:Coeff) (m:Plane):=leadingTag f= -2 ∧ 0<tr f m ∧ Aligned f m ∧ ∃z,Hot f z
theorem Safe.near (hs:Safe f m):∀ᶠu in 𝓝 (f,m),Safe u.1 u.2:=by
  obtain ⟨hl,ht,hm,z,hz⟩:=hs
  have hi:=Zeros.leading_persists (leading_of_good_infinity (SaddleForm.infinity_good hl))
  filter_upwards [(continuous_fst.tendsto (f,m)).eventually hi,
    Zeros.tr_continuous.continuousAt.eventually_const_lt ht,hm.near,
    (continuous_fst.tendsto (f,m)).eventually hz.near] with u hu ht hm hz
  exact ⟨hu.2.trans hl,ht,hm,hz⟩
theorem Safe.no_three (hs:Safe f m) (he:vel f m=0):¬Hold 3 f m:=by
  obtain ⟨hl,ht,hm,z,hz⟩:=hs
  obtain ⟨p,⟨M,u,h,hd⟩,hp⟩:=least hl
  intro hv
  have hw:=hv.push h
  have hk:Enough p.make (act M m+u):=hw.mono fun _ hv hz=>(show (2:ℕ∞)≤3 by norm_num).trans (hv hz)
  have hh:=under hp (ht.trans_eq (h.eigenvalues m).1.symm) (zero_push h he)
    (hm.push h hd).height (hz.push h hd) hk
  obtain ⟨v,⟨hz,hj⟩,hv⟩:=(hh.and_eventually hw).exists
  have ha:(3:ℕ∞)≤2:=(hv hz).trans hj.ceiling
  norm_num at ha
theorem Safe.ceiling (hs:Safe f m):Ceiling (field f) m:=by
  by_contra! he
  have hx:(3:ℕ∞)≤((field f).nest m).encard:=by
    change ¬ ((field f).nest m).encard≤2 at he
    exact le_of_not_gt (fun hs=>he ((ENat.lt_add_one_iff (by simp:(2:ℕ∞)≠⊤)).mp hs))
  obtain ⟨u,z,hz,hc,hg⟩:=Retention.one_nest_physical (n:=3) (by decide) hx
  have ht:Tendsto z (𝓝[>] 0) (𝓝 m):=hz ▸ hc.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨a,ha,hb⟩:=(((Perturb.deform_limit u).prodMk_nhds ht).eventually hs.near |>.and hg).exists
  let g:=Perturb.deform f u a
  have hd:3≤((field g).hyperbolicNest (z a)).encard:=hb
  have hv:occupied g (z a):=encard_ne_zero.mp (ne_of_gt
    (((by norm_num:(0:ℕ∞)<3).trans_le hd).trans_le (encard_mono (fun _ e=>e.1))))
  exact ha.no_three ((field_eval ..).symm.trans (occupied_good hv).1) (holds (by decide) hd)

end Chambers.Hinge
