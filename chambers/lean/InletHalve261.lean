import InletVector261

/-! At a positive trace the marked nonexpanding return survives
    every decrease in the positive coefficient of y². -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
open Chambers.Sct.Inlet.Hit
variable {a:Sheet}
theorem closure_filter {X:Type*} [TopologicalSpace X] {x:X} {S:Set X} (hx:x∈closure S):
    ∃l:Ultrafilter X,(l:Filter X)≤𝓝 x ∧ ∀ᶠ i in (l:Filter X),i∈S:=by
  let :NeBot (𝓝[S] x):=mem_closure_iff_nhdsWithin_neBot.mp hx
  exact ⟨Ultrafilter.of (𝓝[S] x),(Ultrafilter.of_le _).trans nhdsWithin_le_nhds,
    eventually_mem_nhdsWithin.filter_mono (Ultrafilter.of_le _)⟩
namespace Vector
def cut:Vector:=⟨0,-1,0⟩
theorem cut_drift:cut.drift=lowerC:=by simp [lowerC,drift,cut]
variable {r v:ℝ}
theorem lower_fits (h:a.Valid) (hs:a.Split) (hr:r∈Ico 0 a.C):∃z,cut.Fits a r z:=by
  rcases hr.1.eq_or_lt with he|he
  · rw [←he];exact ⟨a,cut.base h hs⟩
  have hu:=(h.plateau hs).un
  apply Rectangle.split_of_sample (x:=a.u) h.1 (by simpa [cut,sub_eq_add_neg] using sub_pos.mpr hr.2)
    (by simpa [cut] using h.pos) hu
  rw [sample,Rectangle.sample]
  simpa [cut,track] using mul_neg_of_pos_of_neg he (neg_neg_of_pos (show 0<1-a.u by linarith only [hu]))
theorem lower_closed (h:a.Valid) (hs:a.Split) (ht:t∈Ioo 0 a.cap) (hr:r∈Ico 0 a.C)
    (hl:r∈closure {v|v∈Ico 0 a.C ∧ ∃x,Down (cut.path a t v) x}):
    ∃δ>(0:ℝ),∀v∈Icc 0 δ,∃x,Down (cut.path a t (r+v)) x:=by
  obtain ⟨z,hz⟩:=lower_fits h hs hr
  have ha:=hz.1.plateau hz.2.1
  have hw:t^2<4*z.Δ:=by rw [hz.2.2.2.2.2];simpa [cut] using h.narrow ht
  obtain ⟨l,hl,hv⟩:=closure_filter hl
  have hf:Tendsto (cut.path a t) l (𝓝 (z.F t)):=by rw [hz.field];exact ((cut.curve a t).tendsto _).mono_left hl
  have hp:∀ᶠ v in (l:Filter ℝ),∃x,Pointed (cut.path a t v,x):=by
    filter_upwards [hv] with v hv
    obtain ⟨y,hy⟩:=lower_fits h hs hv.1
    obtain ⟨x,hx⟩:=hv.2
    rw [←hy.field] at hx ⊢
    exact ⟨x,hx.strong ht.1⟩
  obtain ⟨b,hb⟩:=hp.choice
  obtain ⟨x,hx,_⟩:=holds ha ht.1.le hw.le (fun he=>(ht.1.ne' he).elim) hf hb
  have hd:∃b,fderiv ℝ D (z.F t,x) (cut.drift,b)<0:=by
    rw [cut_drift]
    exact decreaseC (q:=z.q) (B:=z.B) (C:=z.C) (d:=z.Δ) (t:=t) ha.1.1 (add_pos ha.bp ht.1) hx.1 hx.2
  obtain ⟨δ,hδ,he⟩:=hx.advance hw.le (Hit.strong ht.1 hw) hd
  refine ⟨δ,hδ,fun v hv=>?_⟩
  have hh:=he.self_of_nhds hx.2 v hv
  dsimp only [Prod.fst] at hh
  rw [hz.field,drifted] at hh
  exact hh (cut.zero _ _ _)
theorem lower_down (h:a.Valid) (hs:a.Split) (ht:t∈Ioo 0 a.cap) (hi:t∈h.route.seen)
    (hr:r∈Ico 0 a.C):∃x,Down (cut.path a t r) x:=by
  let W: Set ℝ:={v|v∈Ico 0 a.C ∧ ∃x,Down (cut.path a t v) x}
  have he:0∈W:=⟨⟨le_rfl,h.2.2.2.1⟩,by rw [initial];exact (seen h ht).mp hi⟩
  obtain ⟨v,hv,hmax⟩:=(isCompact_Icc.inter_right isClosed_closure).exists_isGreatest
    (show (Icc 0 r∩closure W).Nonempty from ⟨0,⟨le_rfl,hr.1⟩,subset_closure he⟩)
  obtain ⟨δ,hδ,hh⟩:=lower_closed h hs ht ⟨hv.1.1,hv.1.2.trans_lt hr.2⟩ hv.2
  rcases hv.1.2.eq_or_lt with e|e
  · simpa [e] using hh 0 ⟨le_rfl,hδ.le⟩
  let w:=min (r-v) δ
  have hw:0<w:=lt_min (sub_pos.mpr e) hδ
  have hu:v+w∈Icc 0 r:=⟨add_nonneg hv.1.1 hw.le,by unfold w;linarith only [min_le_left (r-v) δ]⟩
  have hh':v+w∈W:=⟨⟨hu.1,hu.2.trans_lt hr.2⟩,hh _ ⟨hw.le,min_le_right ..⟩⟩
  exact ((hmax ⟨hu,subset_closure hh'⟩).not_gt (lt_add_of_pos_right v hw)).elim
end Vector
namespace Sheet
theorem Carries.lower (h:a.Carries f) (hs:a.Split) (hr:x∈Ioo 0 a.C):∃b,Vector.cut.Fits a x b ∧ b.Carries f:=by
  obtain ⟨t,ht⟩:=h.choose.seen_of_trap h.trap
  have hw:t∈Ioo 0 a.cap:=by obtain ⟨_,_,j⟩:=ht;exact j.ht
  apply Vector.Fits.carry h hs hr.1
  intro v hv
  have hh:v∈Ico 0 a.C:=⟨hv.1.le,hv.2.trans_lt hr.2⟩
  obtain ⟨z,hz⟩:=Vector.lower_fits h.choose hs hh
  exact ⟨z,hz,hz.support hw.1 (by simpa [Vector.cut] using h.choose.narrow hw) (Vector.lower_down h.choose hs hw ht hh)⟩
theorem Carries.required (h:a.Carries f) (hs:a.Split) (hn:¬Origin f):a.Rich ∧ a.C/2≤a.Λ:=by
  have he:0<a.sign:=lt_of_not_ge fun he=>hn (start h.choose hs he h)
  have hp:=(h.choose.plateau hs)
  obtain ⟨b,hb,hf⟩:=h.lower hs ⟨half_pos hp.cp,half_lt_self hp.cp⟩
  have hg:0<b.sign:=lt_of_not_ge fun he=>hn (start hb.1 hb.2.1 he hf)
  have hh:0<b.Λ:=by rw [hb.1.res];exact mul_pos hg hb.1.pos
  have hw:b.Λ=a.Λ-a.Z*(a.C/2):=by
    unfold Λ Z P;rw [hb.2.2.1,hb.2.2.2.1,hb.2.2.2.2.1,hb.2.2.2.2.2];dsimp [Vector.cut];ring
  have hj:1≤a.Z:=by unfold Z P;linarith only [hp.bp,hp.1.1]
  exact ⟨h.choose.demand he h.trap,by linarith only [hh,hw,mul_le_mul_of_nonneg_right hj (half_pos hp.cp).le]⟩
end Sheet
end Chambers.Sct.Inlet
