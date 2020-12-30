main: Gizmos Simulations ClosedClasses

CMD = coqc -R ~/Documents/classes/6.822/frap Frap

clean:
	rm -f *.vo *.glob *.aux .lia.cache .nia.cache *.vok *.vos .*.aux

.PHONY:
	main
	clean
	Gizmos
	Simulations
	ClosedClasses

Gizmos:
	$(CMD) Gizmos.v

Simulations:
	$(CMD) Simulations.v

ClosedClasses:
	$(CMD) ClosedClasses.v