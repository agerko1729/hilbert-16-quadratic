import SecLow261
import SecAdvance261
import SecNormalize261
import SecCubic261

/-! One chamber suffices on the clean side. A single
remaining obstruction is an approached weak repeller
with negative saddle trace. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.SecWeak
open Chambers.Affine Node.Elliptic
variable {f g : Coeff} {a b h d : ℝ}

theorem approaches_generic (hg : Gap a b h) (hd : delta (S a b h d)<0)
    (hf : Hopf.approaches f (S a b h d)) :
    ∃ d', d'≠0 ∧ ell a b h d'≠0 ∧ delta (S a b h d')<0 ∧ Hopf.approaches f (S a b h d') := by
  have hc : Continuous (S a b h) := continuousS continuous_const continuous_const continuous_const continuous_id
  have he : Continuous (ell a b h) := by unfold ell;fun_prop
  have hv : ∀ᶠ d' in 𝓝[>] d, d'≠0 := by
    by_cases hn : d=0
    · rw [hn];exact eventually_mem_nhdsWithin.mono (fun d' h => (show 0<d' from h).ne')
    exact (eventually_ne_nhds hn).filter_mono nhdsWithin_le_nhds
  have hh : ∀ᶠ d' in 𝓝[>] d, ell a b h d'≠0 := by
    by_cases hn : ell a b h d=0
    · filter_upwards [self_mem_nhdsWithin] with d' hd
      apply ne_of_gt
      unfold ell at hn ⊢
      linarith only [hn,mul_lt_mul_of_pos_left (show d<d' from hd) (show 0<a+3*b by linarith only [hg.1,hg.bpos])]
    exact (he.continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds
  exact (hv.and (hh.and (((continuous_delta.comp hc).continuousAt.eventually_lt_const hd).and
    ((hc.tendsto d).eventually hf.near) |>.filter_mono nhdsWithin_le_nhds))).exists

theorem attractor (hg : Gap a b h) (hd : delta (S a b h d)<0) (he : 0<ell a b h d)
    (hf : Hopf.approaches f (S a b h d)) (ho : (field f).cycles.encard ≤ 1) : Hopf.approaches f base := by
  rcases lt_or_ge 0 d with hp|hp
  · exact (show Matched a b h d from ⟨hg,hd,hp,he⟩).reaches.mp hf
  have hv : Hopf.first (S a b h d) 0<0 := by rw [first];exact neg_neg_of_pos he
  have ha := (hg.weak hd).arrived hv hf ho
  have hh {t : ℝ} (ht : d≤t) : 0<ell a b h t := by
    unfold ell at he ⊢
    linarith only [he,mul_le_mul_of_nonneg_left ht (show 0≤a+3*b by linarith only [hg.1,hg.bpos])]
  have hm : ∀ g ∈ (S a b h) '' Icc d 0, vel g 0=0 ∧ tr g 0=0 ∧ Hopf.available g := by
    rintro _ ⟨t,ht,rfl⟩
    have hu := (hg.turn ht.1).clean (hg.weak (hg.advance hd he ht)) ha hv (rotor ..)
    exact ⟨(origin ..).1,(origin ..).2.1,clean_available hu (by rw [first];exact neg_neg_of_pos (hh ht.1))⟩
  have hc : Continuous (S a b h) := continuousS continuous_const continuous_const continuous_const continuous_id
  have hw := (isPreconnected_Icc (a:=d) (b:=0)).image (S a b h) hc.continuousOn
  have ht := hf.wall hw hm (mem_image_of_mem _ ⟨le_rfl,hp⟩) (mem_image_of_mem _ ⟨hp,le_rfl⟩)
  have ho := (continuous_delta.comp hc).continuousAt.eventually_lt_const (hg.advance hd he ⟨hp,le_rfl⟩)
  obtain ⟨t,hp',ht,hd'⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (0:ℝ))).and
    (((hc.tendsto 0).eventually ht.near).and ho |>.filter_mono nhdsWithin_le_nhds)).exists
  exact (show Matched a b h t from ⟨hg,hd',hp',hh (hp.trans (le_of_lt hp'))⟩).reaches.mp ht

theorem opposite (hg : Gap a b h) (hd : delta (S a b h d)<0) (he : ell a b h d<0)
    (hf : Hopf.approaches f (S a b h d)) (ho : (field f).cycles.encard=1) (hn : d<0) : False := by
  let k := S a b (-h) (-d)
  let m := S a b h d
  have hi : delta k<0 := by rw [show delta k=delta (S a b h d) by simp [delta,Binary.delta,k,S];ring];exact hd
  have hs : Hopf.first k 0<0 := by
    rw [show k=S a b (-h) (-d) from rfl,first,show -ell a b (-h) (-d)=ell a b h d by unfold ell;ring]
    exact he
  have hg' : Gap a b (-h) := ⟨hg.1,by simpa using hg.2⟩
  have hw : Hopf.Clean k 0 := (hg'.weak hi).matched hs (hg'.falls (neg_pos.mpr hn))
  have hv := (Wheel.bias_limit k (-1)).prodMk_nhds (tendsto_const_nhds (x:=(0:Plane)))
  have hh := hv.eventually (hw.near (Hopf.cubic hw.zero hw.trace hw.positive hs.ne))
  have h' := (Wheel.bias_limit m 1).eventually hf
  simp only [one_mul,neg_one_mul] at hh h'
  obtain ⟨t,ht,hh,ha⟩ := (eventually_mem_nhdsWithin.and (hh.and h')).exists
  change 0<t at ht
  have h₀ : tr (Wheel.bias k (-t)) 0<0 := by rw [Wheel.bias_tr,hw.trace];linarith
  have h₁ : tr (Wheel.bias m t) 0>0 := by rw [Wheel.bias_tr,(origin ..).2.1];linarith
  have hk := ((hh (by simp [Wheel.bias_vel,hw.zero])).1 (mul_pos_of_neg_of_neg h₀ hs)).2
  have hm := ha ⟨((rotor ..).biased _).base,h₁⟩
  have he := mk_eq_of_joined hm.joined_subtype
  have ht : (sphereOrbits f).encard = (sphereOrbits (Wheel.bias m t)).encard :=
    Capture.count_constant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.mp he) mem_connectedComponent
  rw [sphere_count_eq (nonneutral hm.source_mem),sphere_count_eq (nonneutral hm.target_mem),ho] at ht
  have he : Wheel.bias k (-t)=reflect (-(Wheel.bias m t)) := by
    ext i;fin_cases i <;> simp [Wheel.bias,k,m,S,reflect]
    ring
  have hh := congrArg Prod.fst ((sizes_neg (Wheel.bias m t) 0).trans (sizes_reflect (-(Wheel.bias m t)) 0))
  change (field (Wheel.bias m t)).cycles.encard=(field (reflect (-(Wheel.bias m t)))).cycles.encard at hh
  rw [←he,hk,encard_empty,←ht] at hh
  exact one_ne_zero hh

theorem alternative (hf : f ∈ U) (hs : Node.Source f 0) (hr : Wheel.Rotor f)
    (ho : (sizes f 0).2=1) (ha : angularTag f=1) (hl : leadingTag f=0) :
    Hopf.approaches f base ∨ ∃ a b h d, Gap a b h ∧ delta (S a b h d)<0 ∧ 0<d ∧
      ell a b h d<0 ∧ Hopf.approaches f (S a b h d) := by
  have hs' : Sole f := ⟨hs.1,hs.2.1,hs.2.2.2⟩
  have hc : (field f).cycles.encard=1 := by
    have he : (field f).cycles=(field f).nest 0 := by
      ext G;exact ⟨fun h => ⟨h,(field_eval _ _).trans hs.1,hs'.surrounds _ h.1⟩,fun h => h.1⟩
    rw [he];exact ho
  obtain ⟨k,hk,hf⟩ := Node.Elliptic.access hf hs hr ho ha hl
  obtain ⟨a,b,h,d,hg,hd,hf⟩ := normalized hk.weak hf
  obtain ⟨d,hn,he,hd,hf⟩ := approaches_generic hg hd hf
  rcases lt_or_gt_of_ne he with he|he
  swap;exact .inl (attractor hg hd he hf hc.le)
  rcases lt_or_gt_of_ne hn with hn|hn
  · exact (opposite hg hd he hf hc hn).elim
  exact .inr ⟨a,b,h,d,hg,hd,hn,he,hf⟩

end Chambers.SecWeak
