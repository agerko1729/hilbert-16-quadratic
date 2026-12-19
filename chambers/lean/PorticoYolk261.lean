import PorticoYard261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
variable {u z:Data} {s r:ℝ}
lemma Three.cool (h:Three u x t y) (ha:a u<0) (hs:score u<0)
    (he:vel (model u) p=0) (hn:p≠0) (hh:Hinge.Fair (model u) 0 p):p.2<0:=by
  have hx:=neg_of_mul_pos_right h.2.2.2.1 ha.le
  have ht:=pos_of_mul_neg_right h.2.2.2.2.1 ha.le
  have hy:=neg_of_mul_pos_right h.2.2.2.2.2 ha.le
  obtain ⟨s,hk,rfl,_⟩:=locate he (fun hi=>hn (no_flat ha.ne he (trace.trans hi)))
  rcases h.roots hk with rfl|rfl|rfl
  · exact one_div_neg.mpr hx
  · have hm (l r:ℝ) (hl:P u l≠0) (hd:s≠l) (hu:u=radial (a u) s l r):
        0<a u*(s-l)^3*signal u r:=by
      have hb:H u l=0:=by rw [hu,radial_poly];ring
      rw [←edge hu ht.ne' hl]
      exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero ht.ne' hl)) (hh _ (stationary hb hl) (knots hd.symm hl ht.ne') (knot_ne hl))
    have hw:=hm x y hx.ne h.1.ne' (h.2.2.1.trans (by unfold radial;ext <;>dsimp <;>ring))
    have hv:=hm y x hy.ne h.2.1.ne (h.2.2.1.trans (by unfold radial;ext <;>dsimp <;>ring))
    have hd:=neg_of_mul_pos_right hw (mul_nonpos_of_nonpos_of_nonneg ha.le (pow_nonneg (sub_nonneg.mpr h.1.le) _))
    have hg:=pos_of_mul_pos_right hv (mul_nonneg_of_nonpos_of_nonpos ha.le ((by decide:Odd (3:ℕ)).pow_nonpos (sub_nonpos.mpr h.2.1.le)))
    unfold signal at hd hg
    linarith only [hd,hg,mul_neg_of_neg_of_pos hs (sub_pos.mpr (h.1.trans h.2.1))]
  exact one_div_neg.mpr hy
end Data
namespace Ridge
open Data (model score a c)
variable {T:Trail} {s:ℝ}
lemma Trail.Along.ember (h:T.Along x y) (hv:Data.Ember f (T.here x)) (ho:Solo f)
    (hy:0<score (T.here y)):∃z,Data.Crest f z:=by
  obtain ⟨t,ht,he⟩:=intermediate_value_Ioo h.1 (Data.ratio.comp_continuousOn h.flow) ⟨hv.2.1,hy⟩
  have he':score (T.here t)=0:=he
  have h₁ (s:ℝ):s∈Ico x t→Data.Ember f (T.here s):=by
    intro hs
    refine Data.suggest hv (h.flow.mono (Icc_subset_Icc_right (hs.2.trans ht.2).le)) (fun _ hh=>hh.open' ho) ?_ s ⟨hs.1,le_rfl⟩
    intro r hr hh
    have h₂:r∈Icc x y:=⟨hr.1.le,hr.2.trans (hs.2.trans ht.2).le⟩
    have hi:score (T.here r)<0:=(h.grows h₂ ⟨ht.1.le,ht.2.le⟩ (hr.2.trans_lt hs.2)).trans_eq he
    have hc:0<c (T.here r):=(h.ready _ h₂).1
    have ha:a (T.here r)<0:=by unfold score at hi;linarith only [hi,hc]
    have hl:=h.region h₂
    obtain ⟨w,hw⟩:=h.2.2 _ h₂
    obtain ⟨hb,hd⟩:=Data.approach hw.ode ho hh
    have hm:=h.bill h₂ hw
    obtain ⟨_,_,_,hq⟩:=hl.three ha.ne
    exact ⟨hl,hi,hb,Data.unloop hl (Data.taut hl hi.ne (Data.live hl hi ho hb)) ha.ne
      ⟨hm.1,hm.2,fun p he hn hg=>hm.3 p he (hq.cool ha hi he hn hg)⟩ hd⟩
  have hh:∃ᶠr in 𝓝[<] t,Data.Ember f (T.here r):=by
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsLT ht.1] with r hr
    exact h₁ r ⟨hr.1.le,hr.2⟩
  have hg:t∈Icc x y:=⟨ht.1.le,ht.2.le⟩
  have ha:a (T.here t)<0:=by
    have hc:0<c (T.here t):=(h.ready _ hg).1
    unfold score at he';linarith only [he',hc]
  obtain ⟨_,hw⟩:=h.2.2 _ hg
  exact (show Data.Quench f (T.here t) from
    ⟨h.region hg,ha.ne,he',(hw.ode.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).frequently hh⟩).crest ho
end Ridge
namespace Data
variable {u:Data}
lemma Ember.cold (h:Ember f u) (hv:Solo f) (ha:a u<0):∃z,Crest f z:=by
  obtain ⟨x,t,y,hp⟩:=h.1.three ha.ne
  obtain ⟨w,⟨he,r,hr,ht⟩,hg⟩:=(hp.perturb.and_eventually (h.open' hv)).exists
  have hh:a w<0:=he.trans_lt ha
  have hc:0<c w:=(colours hg.1 hg.2.1 (live hg.1 hg.2.1 hv hg.2.2.1)).resolve_left (fun h=>hh.not_ge h.1.le) |>.2
  obtain ⟨T,s,hs,h₀,he⟩:=Ridge.port hr hh hc ht hg.1
  apply hs.ember (h₀.symm ▸ hg) hv
  unfold score;rw [he,zero_add]
  exact (hs.ready _ ⟨hs.1,le_rfl⟩).1
end Data
end Chambers.Portico
