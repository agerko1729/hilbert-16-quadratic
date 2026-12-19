import SkiesJetQuintic261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Jet
open Chambers.Affine Wheel Trine FourCycles.Focus.General
open FourCycles.Confinement (LyapOrder delta HasRay freq)
open FourCycles.Confinement.Hopf (band_birth inner_sign near_good)
variable {w:Data}
theorem small_signal {n:ℕ} (h:w.Roots) (ht:Weak w) (P:LyapOrder (field w.f) w.q (2*n)) (hp:0<P.c):Signal w:=by
  have hr:=Hopf.zeroTrace ht h.marked.2.1.2
  have he: (field w.f).eval w.q=0:=(field_eval _ _).trans h.zn.2.1
  obtain ⟨L,hL,hn⟩:=band_birth P hr he zero_lt_one
  obtain ⟨r,hh,hs⟩:=Hopf.stable_test P hr (mul_pos hp zero_lt_one) hL
  have hd:=(Hopf.params.tendsto (w.f,w.q)).eventually (hn.and (near_good hr))
  have hu:Tendsto (fun t=>((atRate w t).f,w.q)) (𝓝[<] (0:ℝ)) (𝓝 (w.f,w.q)):=by
    simpa only [rzero h ht] using (((continuous_rate h).prodMk (continuous_const (y:=w.q))).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s:=Iio 0))
  have hj:∀ᶠ t in 𝓝[<] (0:ℝ),t<0:=self_mem_nhdsWithin
  obtain ⟨t,ht,hq,hm,hl⟩:=(hj.and (hu.eventually (hs.and hd))).exists
  let z:=atRate w t
  have hz:=at_roots h t
  have he':(field z.f).eval z.q=0:=(field_eval _ _).trans hz.zn.2.1
  have hg:z.q∈(field z.f).good:=hl he'
  have hy:0<(field z.f).trace z.q*(-1):=by rw [field_trace,mul_neg_one];exact neg_pos.mpr (at_neg h ht)
  have ha:∀s∈Ioo 0 L,HasRay (field z.f) z.q s:=(hm he').1
  obtain ⟨s,hs,hv⟩:=((show ∀ᶠ x in 𝓝[>] (0:ℝ),x∈Ioo 0 r from Ioo_mem_nhdsGT hh.1).and
    ((inner_sign hg hy).filter_mono nhdsWithin_le_nhds)).exists
  have h₁:FourCycles.Confinement.delta (field z.f) z.q s<0:=by
    have he:=hv (ha _ ⟨hs.1,hs.2.trans hh.2⟩);linarith only [he]
  have h₂:0<FourCycles.Confinement.delta (field z.f) z.q r:=by
    have he:=hq hz.zn.2.1;rw [mul_one] at he;exact he
  have hl' : ∀t∈Icc s r,HasRay z.profileC.field z.q t:=by
    rw [←hz.spec];exact fun t ht=>ha t ⟨hs.1.trans_le ht.1,ht.2.trans_lt hh.2⟩
  have ho:=mul_neg_of_neg_of_pos h₁ h₂
  rw [hz.spec] at ho
  obtain ⟨a,_,hc⟩:=Ray.between (mark_ray hz) hl' hs.2 ho
  obtain ⟨G,_,hi,hG⟩:=hc.realize (mark_ray hz) (level_ray hz)
  exact ⟨t,ht,G,hz.spec.symm ▸ hG.1,hi,hz.zn.2.1⟩

theorem first_signal (h:w.Roots) (ht:Weak w) (he:0<ell w):Signal w:=by
  obtain ⟨u,hu,hg⟩:=first_mul h ht
  have hp:0<Hopf.first w.f w.q:=hg.symm ▸ mul_pos hu he
  have hn:0<D4 (mode (field w.f) w.q):=pos_of_mul_pos_right hp (by norm_num)
  have hr:=Hopf.zeroTrace ht h.marked.2.1.2
  apply small_signal (n:=1) h ht (order hr (F4 _) hn.ne')
  exact mul_pos (div_pos hr.wpos (pow_pos hr.wpos _)) hn
theorem last_signal (h:Sheet w) (he:ell w=0):Signal w:=by
  obtain ⟨ha,hb⟩:=positive_second h he
  have hr:=Hopf.zeroTrace h.ht h.h.marked.2.1.2
  have hn:D4 (mode (field w.f) w.q)=0:=by simpa [Hopf.first] using ha
  apply small_signal (n:=2) h.h h.ht (order hr (F6 _ hn) hb.ne')
  exact mul_pos (div_pos hr.wpos (pow_pos hr.wpos _)) hb
end Chambers.Skies.Median.Jet