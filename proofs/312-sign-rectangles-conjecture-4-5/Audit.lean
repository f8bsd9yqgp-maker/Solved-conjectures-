import ASRRecurrenceVerified
import ASRDiagonal

namespace ASR312

/-- Full resolution of the original, unrestricted Conjecture 4.5:
the literal closed form equals the count defined by arbitrary
312-avoiding square ASM extensions for all stated dimensions. -/
theorem hongesberg_konvalinka_linusson_conjecture_4_5 :
    HongesbergKonvalinkaLinussonConj45 :=
  conjecture45_from_published_inputs actual_asr_recurrences formula_square_verified

#print axioms hongesberg_konvalinka_linusson_conjecture_4_5
end ASR312
