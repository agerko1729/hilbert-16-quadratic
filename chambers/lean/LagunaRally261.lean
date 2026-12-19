import LagunaSki261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Lagoon.Bar.Break.Vary
variable {a j b k:ℝ} {n:ℕ}
theorem lift.go (h:lift a n) (hj:0<j) (hs:(rail a j 0).spark f) (ht:1≤t):(path a j n t).spark f:=by
  have ha:0<a:=by linarith only [h.hi]
  let T:=Icc (1:ℝ) t
  let L:=fun x:T=>path a j n x
  have hl:Continuous L:=continuous_iff_continuousAt.mpr fun x=>
    (path_smooth ha.ne' (zero_lt_one.trans_le x.property.1).ne').continuousAt.comp continuous_subtype_val.continuousAt
  have hk:CompactSpace T:=isCompact_iff_compactSpace.mp isCompact_Icc
  let W:=L ⁻¹' {X:Bar|X.spark f}
  have hc:IsCompact W:=((closed_spark f).preimage hl).isCompact
  have hz:(path a j n 1).spark f:=by rwa [begin_path]
  obtain ⟨x,hx,hm⟩:=hc.exists_isMaxOn ⟨⟨1,left_mem_Icc.mpr ht⟩,hz⟩ continuous_subtype_val.continuousOn
  have hr:(path a j n x.val).spark f:=hx
  rcases x.property.2.eq_or_lt with he|he
  · rwa [he] at hr
  have hi:0<x.val:=zero_lt_one.trans_le x.property.1
  have hh:lift (a*x.val^n) n:=h.inc (le_mul_of_one_le_right ha.le (one_le_pow₀ x.property.1))
  have hv:=hh.speed (div_pos hj hi) hr
  let F:=fun r=>x.val*trans (a*x.val^n) n r
  have hg:Continuous F:=by unfold F trans;fun_prop
  obtain ⟨r,hp,hv,hk⟩:=(eventually_mem_nhdsWithin.and (hv.and
    ((hg.continuousAt.eventually_lt_const (show F 0<t by simpa [F,trans] using he)).filter_mono nhdsWithin_le_nhds))).exists
  have hu:x.val<F r:=lt_mul_of_one_lt_right hi (lt_add_of_pos_right 1 (mul_pos (zero_lt_one.trans hh.control.1) hp))
  change ∀ᶠ X in 𝓝 (path (a*x.val^n) (j/x.val) n (trans (a*x.val^n) n r)),X.floe → X.bright f at hv
  rw [crossed] at hv
  have ht:(path a j n (F r)).bank:=⟨le_rfl,le_rfl⟩
  let z:T:=⟨F r,x.property.1.trans hu.le,hk.le⟩
  have hw:z∈W:=(ht.dense.and_eventually hv).mono fun _ h=>h.2 h.1
  exact (hu.not_ge (hm hw)).elim
theorem go_a (ha:3<a) (hj:0<j) (hs:(rail a j 0).spark f) (ht:a≤b):
    ∃k>0,(rail b k 0).spark f:=by
  have hv:0<a:=by linarith only [ha]
  let x:=Real.sqrt (b/a)
  let t:=Real.sqrt x
  have hh:1≤b/a:=(one_le_div hv).mpr ht
  have hy:1≤x:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hh
  have hu:1≤t:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hy
  have h₁:t^2=x:=Real.sq_sqrt (zero_le_one.trans hy)
  have h₂:x^2=b/a:=Real.sq_sqrt (zero_le_one.trans hh)
  have he:a*t^4=b:=by rw [show t^4=(t^2)^2 by ring,h₁,h₂,mul_div_cancel₀ _ hv.ne']
  have hx:lift a 4:=.inl ⟨rfl,ha⟩
  have hk:=hx.go hj hs hu
  rw [path,he] at hk
  exact ⟨_,div_pos hj (zero_lt_one.trans_le hu),hk⟩
theorem matchJ (ha:4<a) (hj:0<j) (hk:j≤k) (h:(rail a j 0).spark f) (h':(rail a k 0).spark g):JoinedIn Chambers.U f g:=by
  have hb:3<a:=by linarith only [ha]
  let c:=k/j
  have hc:1≤c:=(one_le_div hj).mpr hk
  have hd:0<c:=zero_lt_one.trans_le hc
  have he:k=j*c:=(mul_div_cancel₀ k hj.ne').symm
  have hp:lift a 4:=.inl ⟨rfl,hb⟩
  have hq:lift a 3:=.inr ⟨rfl,ha⟩
  have hu:=hp.go (t:=c^3) hj h (one_le_pow₀ hc)
  have hv:=hq.go (t:=c^4) (hj.trans_le hk) h' (one_le_pow₀ hc)
  change (rail (a*(c^3)^4) (j/c^3) 0).spark f at hu
  change (rail (a*(c^4)^3) (k/c^4) 0).spark g at hv
  rw [show (c^4)^3=(c^3)^4 by ring,show k/c^4=j/c^3 by rw [he];field_simp] at hv
  exact join (hb.trans_le (le_mul_of_one_le_right (by linarith only [ha]) (one_le_pow₀ (one_le_pow₀ hc)))) (by positivity) hu hv
end Lagoon.Bar.Break.Vary
theorem Lagoon.Bar.Link.join (h:Lagoon.Bar.Link f) (k:Lagoon.Bar.Link g):JoinedIn Chambers.U f g:=by
  obtain ⟨a,j,ha,hj,h⟩:=h
  obtain ⟨b,l,hb,hl,k⟩:=k
  obtain ⟨s,hs,h⟩:=Lagoon.Bar.Break.Vary.go_a ha hj h (show a≤a+b by linarith only [hb])
  obtain ⟨t,ht,k⟩:=Lagoon.Bar.Break.Vary.go_a hb hl k (show b≤a+b by linarith only [ha])
  have hv:4<a+b:=by linarith only [ha,hb]
  rcases le_total s t with hh|hh
  · exact Lagoon.Bar.Break.Vary.matchJ hv hs hh h k
  exact (Lagoon.Bar.Break.Vary.matchJ hv ht hh k h).symm
theorem Sheet.Flue.join (h:Sheet.Flue f) (k:Sheet.Flue g):JoinedIn Chambers.U f g:=h.link.join k.link
end Chambers.Sct.Inlet
