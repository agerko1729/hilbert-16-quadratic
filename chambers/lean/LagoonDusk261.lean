import LagoonMild261

/-! The clean simple weak attractors where the active saddle
    contracts reach a common chamber through the overlap strip. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Inlet
open Chambers.Affine Wheel
variable {f g k : Coeff} {K H G : Set Plane} {p : Plane} {s t x y : ℝ}
namespace Sheet
variable {a b:Sheet}
def midHeight (a:Sheet):=(max a.v a.stepLow+a.W)/2
def overcast (a:Sheet):=a.level a.midHeight
theorem clear.ready (h:a.clear):Hopf.available (a.F 0):=Node.Elliptic.clean_available h.2.2.1 (h.1.attracts h.2.2.2)
theorem aimed.join (h:a.aimed f) (k:a.aimed g):JoinedIn U f g:=
  Hopf.approaches.unique h k (a.mark _).1 (a.mark _).2.1
theorem aimed.travel {S:Set Sheet} (h:a.aimed f) (hc:IsPreconnected S) (hh:∀x∈S,x.clear)
    (ha:a∈S) (hb:b∈S):b.aimed f:=by
  have hv:Continuous (fun a:Sheet=>a.F 0):=cont.comp (continuous_id.prodMk continuous_const)
  refine Hopf.approaches.wall h (hc.image _ hv.continuousOn) ?_ (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  rintro _ ⟨x,hx,rfl⟩;exact ⟨(x.mark _).1,(x.mark _).2.1,(hh _ hx).ready⟩
theorem Inner.span (hi:a.Inner) (h:a.q∈Ioo 0 1):max a.v a.stepLow<a.W:=by
  have hv:=hi.2.1.trans hi.2.2
  have he:(a.W-a.stepLow)*a.q=(a.v-a.u)*a.P:=by unfold W stepLow P;field_simp [h.1.ne'];ring
  have hp:0<a.P:=by unfold P;linarith only [h.1]
  refine max_lt ?_ (sub_pos.mp (pos_of_mul_pos_left ((mul_pos (sub_pos.mpr hv) hp).trans_eq he.symm) h.1.le))
  unfold W;linarith only [hi.2.1,div_pos (show 0<1+a.v by linarith only [hi.2.2]) h.1]
theorem Inner.mild (hi:a.Inner) (h:a.q∈Ioo 0 1) (hv:a.v<a.w)
    (hl:a.σ 0≤0 → a.stepLow<a.w) (hu:0≤a.σ 0 → a.w<a.W):a.Mild:=by
  have hn (hh:a.σ 0≤0):a.atTrace a.u 0<0:=by
    rw [a.cut_lower h.1.ne'];exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hi.2.1) h.1) (sub_neg.mpr (hl hh))
  have hp (hh:0≤a.σ 0):a.atTrace a.v 0<0:=by
    rw [a.lift_trace h.1.ne'];exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hi.2.2) h.1) (sub_neg.mpr (hu hh))
  refine ⟨hi.valid h hv,hi,?_⟩
  rcases lt_trichotomy (a.σ 0) 0 with hh|hh|hh
  · exact .inl (.inr ⟨hh,hn hh.le⟩)
  · exact .inr ⟨hn hh.le,hp hh.ge⟩
  exact .inl (.inl ⟨hh,hp hh.le⟩)
theorem Inner.overcast (hi:a.Inner) (h:a.q∈Ioo 0 1):a.overcast.Mild:=by
  have hm:=hi.span h
  have h₁:max a.v a.stepLow<a.midHeight:=by unfold midHeight;linarith only [hm]
  have h₂:a.midHeight<a.W:=by unfold midHeight;linarith only [hm]
  exact (show a.overcast.Inner from hi).mild h ((le_max_left ..).trans_lt h₁) (fun _=>(le_max_right ..).trans_lt h₁) (fun _=>h₂)
theorem Mild.to_mid (h:a.Mild) (hf:a.aimed f):a.overcast.aimed f:=by
  have hk:=h.2.1.overcast h.1.1
  let S:=Icc (min a.w a.midHeight) (max a.w a.midHeight)
  have hc:Continuous a.level:=by unfold level;fun_prop
  refine hf.travel (S:=a.level '' S) (isPreconnected_Icc.image _ hc.continuousOn) ?_
    ⟨a.w,⟨min_le_left ..,le_max_left ..⟩,rfl⟩ ⟨a.midHeight,⟨min_le_right ..,le_max_right ..⟩,rfl⟩
  rintro _ ⟨u,hu,rfl⟩
  apply Mild.clear
  apply (show (a.level u).Inner from h.2.1).mild h.1.1 ((lt_min h.1.sorted.2.1 hk.1.sorted.2.1).trans_le hu.1)
  · intro hs;rw [frame_sig] at hs
    exact (lt_min (h.lower hs) (hk.lower (by rwa [overcast,frame_sig]))).trans_le hu.1
  intro hs;rw [frame_sig] at hs
  exact hu.2.trans_lt (max_lt (h.upper hs) (hk.upper (by rwa [overcast,frame_sig])))
def cloud (p:Space):Sheet:=overcast (p.1,(p.2,0))
def clouds:Set Space:=(Ioo 0 1 ×ˢ Ioo 0 1) ×ˢ Ioi 1
def Dusk (f:Coeff):=∃a:Sheet,a.Mild ∧ a.aimed f
theorem Dusk.join (hf:Dusk f) (hg:Dusk g):JoinedIn U f g:=by
  have hc:ContinuousOn cloud clouds:=by
    intro z hz
    have hn:z.1.1≠0:=hz.1.1.1.ne'
    apply ContinuousAt.continuousWithinAt
    unfold cloud overcast level midHeight stepLow W q u v;dsimp;fun_prop
  have hw:IsPreconnected (cloud '' clouds):=((isPreconnected_Ioo.prod isPreconnected_Ioo).prod isPreconnected_Ioi).image _ hc
  have ha (a:Sheet) (h:a.Mild):a.overcast∈cloud '' clouds:=⟨((a.q,a.u),a.v),⟨⟨h.1.1,h.2.1.1,h.2.1.2.1⟩,h.2.1.2.2⟩,rfl⟩
  obtain ⟨a,h,hf⟩:=hf;obtain ⟨b,k,hg⟩:=hg
  have ht:b.overcast.aimed f:=by
    apply (h.to_mid hf).travel hw _ (ha _ h) (ha _ k)
    rintro _ ⟨z,hz,rfl⟩
    exact (Inner.overcast (a:=(z.1,(z.2,0))) ⟨hz.1.2.1,hz.1.2.2,hz.2⟩ hz.1.1).clear
  exact ht.join (k.to_mid hg)
end Sheet
end Chambers.Sct.Inlet
